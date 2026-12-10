/-
Tensorlock security statements: Challenge file for the Lean comparator.

GENERATED FILE.  Built from `TensorlockSingleFile.lean` (the Solution).  It
holds the same definitions, word for word, and the ten headline theorems with
each proof replaced by `sorry`.  The comparator checks that the Solution
proves these same statements, over these same definitions, using only the
permitted axioms.

Headline theorem, if only one name is accepted:

    Tensorlock.haarKey_law_view_eq_of_gram_eq

Full list of theorem names:

    Tensorlock.gram_encrypt                        (T1 Gram leak)
    Tensorlock.exists_orthogonal_of_gram_eq        (T2 orbit)
    Tensorlock.haarKey_law_encrypt_eq_of_gram_eq   (T4 simulation, fixed data)
    Tensorlock.haarKey_law_view_eq_of_gram_eq      (T4 simulation, random data)
    Tensorlock.nonidentifiable_H0                  (T5, class H0)
    Tensorlock.nonidentifiable_H1                  (T5, class H1 lower bound)
    Tensorlock.card_signal_sets_1176               (T6 count)
    Tensorlock.perturbation_floor                  (T7)
    Tensorlock.oracle_law_key_independent          (T8)
    Tensorlock.ncard_answers_le                    (T9)

Permitted axioms: propext, Quot.sound, Classical.choice.

Three proofs are kept in full, not replaced by `sorry`:
`mul_transpose_of_orthogonal`, `abs_entry_le_one`, and `isCompact_orthogonal`.
The definition of `haarKey` needs the compactness instance they supply, and
that definition appears in two of the challenge statements.  Keeping them
identical to the Solution keeps every declaration used in a statement
identical.

Expected output when this file is checked on its own: no errors, and ten
"declaration uses `sorry`" warnings.

Checked locally with Lean v4.37.0-rc2 and the matching Mathlib release.
-/
import Mathlib

namespace Tensorlock

open Matrix MeasureTheory

variable {n D : ℕ}


-- ===================================================================
-- Definitions (identical to the Solution)
-- ===================================================================

/-- A dataset of `n` examples (rows) with `D` coordinates (columns). -/
abbrev Data (n D : ℕ) := Matrix (Fin n) (Fin D) ℝ

/-- A candidate key: a `D × D` real matrix.  Keys are required to be orthogonal
where that matters, by a hypothesis `A ∈ Matrix.orthogonalGroup (Fin D) ℝ`. -/
abbrev Key (D : ℕ) := Matrix (Fin D) (Fin D) ℝ

/-- The Gram matrix `U Uᵀ` of pairwise inner products between examples. -/
def gram (U : Data n D) : Matrix (Fin n) (Fin n) ℝ := U * Uᵀ

/-- The final Tensorlock step, `Z = U A`.  The fixed index shuffle is a
permutation matrix and is absorbed into the orthogonal key `A`. -/
def encrypt (U : Data n D) (A : Key D) : Data n D := U * A

/-- The signal (plaintext) columns of a padded dataset, for signal set `S`. -/
def signalPart (S : Finset (Fin D)) (U : Data n D) :
    Matrix (Fin n) {j // j ∈ S} ℝ :=
  fun i j => U i j.val

/-- The padding columns of a padded dataset, for signal set `S`. -/
def padPart (S : Finset (Fin D)) (U : Data n D) :
    Matrix (Fin n) {j // j ∉ S} ℝ :=
  fun i j => U i j.val

/-- Padding: place plaintext `X` on the coordinates in `S` and padding values
`P` on the others.  Interlaced and external padding are both instances.  The
padding values are arbitrary, so PCA-score bootstrap padding is covered. -/
def pad (S : Finset (Fin D)) (X : Matrix (Fin n) {j // j ∈ S} ℝ)
    (P : Matrix (Fin n) {j // j ∉ S} ℝ) : Data n D :=
  fun i j => if h : j ∈ S then X i ⟨j, h⟩ else P i ⟨j, h⟩

/-- A perturbation map on one padded example. -/
abbrev Perturbation (D : ℕ) := (Fin D → ℝ) → (Fin D → ℝ)

/-- A perturbation moves every coordinate by at most `ε` (e.g. `ε = 0.05`).
The nonlinear cross-coordinate generator of the demonstration notebook
satisfies this bound by construction. -/
def BoundedBy (ε : ℝ) (g : Perturbation D) : Prop :=
  ∀ u j, |g u j - u j| ≤ ε

/-- Apply a perturbation to every example. -/
def perturb (g : Perturbation D) (U : Data n D) : Data n D :=
  fun i => g (U i)

/-- All values lie in the unit interval. -/
def InBox {ι κ : Type*} (M : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1

/-- A complete explanation of a ciphertext: a signal set, a plaintext, padding
values, a bounded perturbation, and an orthogonal key.  The plaintext
dimension of the explanation is `S.card`. -/
structure Explanation (n D : ℕ) (ε : ℝ) where
  /-- The signal coordinates. -/
  S : Finset (Fin D)
  /-- The plaintext dataset. -/
  X : Matrix (Fin n) {j // j ∈ S} ℝ
  /-- The padding values. -/
  P : Matrix (Fin n) {j // j ∉ S} ℝ
  /-- The perturbation. -/
  g : Perturbation D
  g_bounded : BoundedBy ε g
  /-- The key. -/
  A : Key D
  A_orthogonal : A ∈ Matrix.orthogonalGroup (Fin D) ℝ

/-- The ciphertext an explanation produces: pad, perturb, then rotate. -/
def Explanation.ciphertext {ε : ℝ} (e : Explanation n D ε) : Data n D :=
  encrypt (perturb e.g (pad e.S e.X e.P)) e.A

/-- The explanation respects the unit box: plaintext, padding, and the
perturbed padded data all lie in `[0, 1]`. -/
def Explanation.InBox {ε : ℝ} (e : Explanation n D ε) : Prop :=
  Tensorlock.InBox e.X ∧ Tensorlock.InBox e.P ∧
    Tensorlock.InBox (perturb e.g (pad e.S e.X e.P))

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

/-- The answers an adaptive attacker collects in `k` queries.  The strategy
chooses each query from the answers so far; `h` is the oracle. -/
def answers {Q L : Type*} (strategy : List L → Q) (h : Q → L) : ℕ → List L
  | 0 => []
  | k + 1 => answers strategy h k ++ [h (strategy (answers strategy h k))]

-- ===================================================================
-- Key distribution (identical to the Solution, proofs included)
-- ===================================================================

/-- An orthogonal key satisfies `A Aᵀ = 1`. -/
theorem mul_transpose_of_orthogonal {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) : A * Aᵀ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hA
  simpa [Matrix.star_eq_conjTranspose] using h

/-- Every entry of an orthogonal matrix lies in `[-1, 1]`. -/
theorem abs_entry_le_one {A : Key D} (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (i j : Fin D) : |A i j| ≤ 1 := by
  have h := congrFun (congrFun (mul_transpose_of_orthogonal hA) i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hle : A i j * A i j ≤ ∑ k, A i k * A i k :=
    Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [h] at hle
  exact abs_le_one_iff_mul_self_le_one.mpr hle

/-- The orthogonal matrices form a compact set. -/
theorem isCompact_orthogonal :
    IsCompact (Matrix.orthogonalGroup (Fin D) ℝ : Set (Key D)) := by
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin D => Set.univ.pi fun _ : Fin D => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (Matrix.orthogonalGroup (Fin D) ℝ : Set (Key D)) :=
    isClosed_unitary
  refine IsCompact.of_isClosed_subset hbox hclosed ?_
  intro A hA i _ j _
  exact abs_le.mp (abs_entry_le_one hA i j)

instance instCompactSpaceOrthogonal : CompactSpace (Matrix.orthogonalGroup (Fin D) ℝ) :=
  isCompact_iff_compactSpace.mp isCompact_orthogonal

/-- The Haar probability measure on the orthogonal group `O(D)`. -/
noncomputable def haarOrthogonal (D : ℕ) : Measure (Matrix.orthogonalGroup (Fin D) ℝ) :=
  Measure.haarMeasure ⊤

/-- The key distribution: the Haar probability measure on `O(D)`, as a measure
on `D × D` matrices. -/
noncomputable def haarKey (D : ℕ) : Measure (Key D) :=
  (haarOrthogonal D).map Subtype.val

-- ===================================================================
-- Challenge theorems
-- ===================================================================

/-- **T1.** Encryption with an orthogonal key preserves the Gram matrix. -/
theorem gram_encrypt (U : Data n D) {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    gram (encrypt U A) = gram U := by
  sorry

/-- **T2.**  If two datasets have the same Gram matrix, one is an orthogonal
image of the other. -/
theorem exists_orthogonal_of_gram_eq (U V : Data n D) (h : gram U = gram V) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin D) ℝ, V = U * R := by
  sorry

/-- **T4 for the Haar key, fixed data.**  Under a Haar-distributed key, two
datasets with the same Gram matrix give the same ciphertext distribution. -/
theorem haarKey_law_encrypt_eq_of_gram_eq (U V : Data n D) (h : gram U = gram V) :
    (haarKey D).map (encrypt U) = (haarKey D).map (encrypt V) := by
  sorry

/-- **T4 for the Haar key, random data with labels.**  If the key is
Haar-distributed and independent of the data and labels, the attacker's view
`(Z, Y)` has the same distribution for any two random datasets that always
share a Gram matrix. -/
theorem haarKey_law_view_eq_of_gram_eq {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → Data n D} {Y : Ω → L} {A : Ω → Key D}
    (hU : Measurable U) (hV : Measurable V) (hY : Measurable Y)
    (hA : Measurable A) (hAμ : P.map A = haarKey D)
    (hindep : ProbabilityTheory.IndepFun (fun ω => (U ω, V ω, Y ω)) A P)
    (hgram : ∀ ω, gram (U ω) = gram (V ω)) :
    P.map (fun ω => (encrypt (U ω) (A ω), Y ω)) =
      P.map (fun ω => (encrypt (V ω) (A ω), Y ω)) := by
  sorry

/-- **T5, class H0.**  For every ciphertext `Z`, every orthogonal key `A`, and
every signal set `S`, there is an explanation of `Z` with that key and that
signal set.  Its plaintext is the `S`-columns of `Z Aᵀ`.  An attacker with no
plaintext knowledge therefore cannot exclude any key, any signal set, or any
plaintext dimension. -/
theorem nonidentifiable_H0 {ε : ℝ} (hε : 0 ≤ ε) (Z : Data n D) {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) (S : Finset (Fin D)) :
    ∃ e : Explanation n D ε,
      e.S = S ∧ e.A = A ∧ HEq e.X (signalPart S (Z * Aᵀ)) ∧ e.ciphertext = Z := by
  sorry

/-- **T5, class H1 (lower bound).**  Suppose `Z = U₀ A₀` with `U₀` in the unit
box.  Then for every permutation `σ` of the coordinates and every signal set
`S`, there is an in-box explanation of `Z` whose plaintext is the `S`-columns
of the `σ`-permuted `U₀`.  Knowing the value range leaves at least the
coordinate order and the signal set undetermined. -/
theorem nonidentifiable_H1 {ε : ℝ} (hε : 0 ≤ ε) (U₀ : Data n D) (hU₀ : InBox U₀)
    {A₀ : Key D} (hA₀ : A₀ ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (σ : Equiv.Perm (Fin D)) (S : Finset (Fin D)) :
    ∃ e : Explanation n D ε,
      e.S = S ∧ e.InBox ∧
      HEq e.X (signalPart S (U₀.submatrix id σ)) ∧
      e.ciphertext = encrypt U₀ A₀ := by
  sorry

/-- **T6, the manuscript's example.**  With `D = 1176` there are
`2 ^ 1176 - 2` candidate signal sets. -/
theorem card_signal_sets_1176 :
    (Finset.univ.filter
      (fun S : Finset (Fin 1176) => S.Nonempty ∧ S ≠ Finset.univ)).card =
      2 ^ 1176 - 2 := by
  sorry

/-- **T7.**  Perturbation floor.  Given a perturbed example `v` (what the key
alone reveals), every `u'` within `ε` of `v` in each coordinate is the
pre-image of `v` under some `ε`-bounded perturbation. -/
theorem perturbation_floor {ε : ℝ} (v u' : Fin D → ℝ)
    (h : ∀ j, |v j - u' j| ≤ ε) :
    ∃ g : Perturbation D, BoundedBy ε g ∧ g u' = v := by
  sorry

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
      ν.map (fun ω k => train (U * A') Y ω (v k ᵥ* A')) := by
  sorry

/-- **T9.**  Over all possible oracles, an adaptive attacker making `q`
label-only queries sees at most `|L| ^ q` distinct answer transcripts, that
is, at most `q * log₂ |L|` bits. -/
theorem ncard_answers_le {Q L : Type*} [Fintype L] (strategy : List L → Q)
    (q : ℕ) :
    (Set.range (fun h : Q → L => answers strategy h q)).ncard ≤
      Fintype.card L ^ q := by
  sorry

end Tensorlock
