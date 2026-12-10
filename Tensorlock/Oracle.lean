/-
Oracle layer: T8 (the label oracle does not depend on the key, given
orthogonally equivariant training) and T9 (a label-only oracle reveals at most
`q * log₂ |L|` bits in `q` queries).
-/
import Tensorlock.Probability

namespace Tensorlock

open Matrix MeasureTheory

variable {n D : ℕ}

/-- A randomized training procedure: from an encrypted dataset, labels, and a
random seed `ω`, it returns a classifier on encrypted vectors. -/
abbrev Trainer (n D : ℕ) (L Ω : Type*) :=
  Data n D → (Fin n → L) → Ω → (Fin D → ℝ) → L

/-- **Hypothesis for T8.**  Training is orthogonally equivariant in law:
rotating the training data and the queries by the same orthogonal matrix does
not change the joint distribution of the predicted labels.  Fully connected
networks with an isotropic first-layer initialization, trained by gradient
descent, have this property; it is assumed here, not proved. -/
def EquivariantInLaw {L Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    (ν : Measure Ω) (train : Trainer n D L Ω) : Prop :=
  ∀ (U : Data n D) (Y : Fin n → L) (A : Key D),
    A ∈ Matrix.orthogonalGroup (Fin D) ℝ →
    ∀ (q : ℕ) (v : Fin q → Fin D → ℝ),
      ν.map (fun ω k => train (U * A) Y ω (v k ᵥ* A)) =
        ν.map (fun ω k => train U Y ω (v k))

/-- **T8.**  Under equivariant training, the joint distribution of the oracle's
answers to any list of (padded, perturbed) queries is the same for every
orthogonal key.  The oracle alone carries no information about the key. -/
theorem oracle_law_key_independent {L Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] {ν : Measure Ω} {train : Trainer n D L Ω}
    (hT : EquivariantInLaw ν train) (U : Data n D) (Y : Fin n → L)
    {A A' : Key D} (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hA' : A' ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (q : ℕ) (v : Fin q → Fin D → ℝ) :
    ν.map (fun ω k => train (U * A) Y ω (v k ᵥ* A)) =
      ν.map (fun ω k => train (U * A') Y ω (v k ᵥ* A')) :=
  (hT U Y A hA q v).trans (hT U Y A' hA' q v).symm

/-- The answers an adaptive attacker collects in `k` queries.  The strategy
chooses each query from the answers so far; `h` is the oracle. -/
def answers {Q L : Type*} (strategy : List L → Q) (h : Q → L) : ℕ → List L
  | 0 => []
  | k + 1 => answers strategy h k ++ [h (strategy (answers strategy h k))]

/-- After `k` queries the attacker holds exactly `k` answers. -/
theorem length_answers {Q L : Type*} (strategy : List L → Q) (h : Q → L) (k : ℕ) :
    (answers strategy h k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [answers, ih]

/-- **T9.**  Over all possible oracles, an adaptive attacker making `q`
label-only queries sees at most `|L| ^ q` distinct answer transcripts, that
is, at most `q * log₂ |L|` bits. -/
theorem ncard_answers_le {Q L : Type*} [Fintype L] (strategy : List L → Q)
    (q : ℕ) :
    (Set.range (fun h : Q → L => answers strategy h q)).ncard ≤
      Fintype.card L ^ q := by
  classical
  -- Every transcript is a list of exactly `q` labels.
  have hsub : Set.range (fun h : Q → L => answers strategy h q) ⊆
      (fun w : List.Vector L q => w.toList) '' Set.univ := by
    rintro _ ⟨h, rfl⟩
    exact ⟨⟨answers strategy h q, length_answers strategy h q⟩, trivial, rfl⟩
  calc (Set.range (fun h : Q → L => answers strategy h q)).ncard
      ≤ ((fun w : List.Vector L q => w.toList) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set (List.Vector L q)).ncard := Set.ncard_image_le Set.finite_univ
    _ = Fintype.card L ^ q := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_vector]

end Tensorlock

#print axioms Tensorlock.oracle_law_key_independent
#print axioms Tensorlock.ncard_answers_le
