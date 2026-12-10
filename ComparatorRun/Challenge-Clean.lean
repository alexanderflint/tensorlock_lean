import Mathlib

namespace Tensorlock

open Matrix MeasureTheory

variable {n D : ℕ}

abbrev Data (n D : ℕ) := Matrix (Fin n) (Fin D) ℝ

abbrev Key (D : ℕ) := Matrix (Fin D) (Fin D) ℝ

def gram (U : Data n D) : Matrix (Fin n) (Fin n) ℝ := U * Uᵀ

def encrypt (U : Data n D) (A : Key D) : Data n D := U * A

def signalPart (S : Finset (Fin D)) (U : Data n D) :
    Matrix (Fin n) {j // j ∈ S} ℝ :=
  fun i j => U i j.val

def padPart (S : Finset (Fin D)) (U : Data n D) :
    Matrix (Fin n) {j // j ∉ S} ℝ :=
  fun i j => U i j.val

def pad (S : Finset (Fin D)) (X : Matrix (Fin n) {j // j ∈ S} ℝ)
    (P : Matrix (Fin n) {j // j ∉ S} ℝ) : Data n D :=
  fun i j => if h : j ∈ S then X i ⟨j, h⟩ else P i ⟨j, h⟩

abbrev Perturbation (D : ℕ) := (Fin D → ℝ) → (Fin D → ℝ)

def BoundedBy (ε : ℝ) (g : Perturbation D) : Prop :=
  ∀ u j, |g u j - u j| ≤ ε

def perturb (g : Perturbation D) (U : Data n D) : Data n D :=
  fun i => g (U i)

def InBox {ι κ : Type*} (M : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1

structure Explanation (n D : ℕ) (ε : ℝ) where
  S : Finset (Fin D)
  X : Matrix (Fin n) {j // j ∈ S} ℝ
  P : Matrix (Fin n) {j // j ∉ S} ℝ
  g : Perturbation D
  g_bounded : BoundedBy ε g
  A : Key D
  A_orthogonal : A ∈ Matrix.orthogonalGroup (Fin D) ℝ

def Explanation.ciphertext {ε : ℝ} (e : Explanation n D ε) : Data n D :=
  encrypt (perturb e.g (pad e.S e.X e.P)) e.A

def Explanation.InBox {ε : ℝ} (e : Explanation n D ε) : Prop :=
  Tensorlock.InBox e.X ∧ Tensorlock.InBox e.P ∧
    Tensorlock.InBox (perturb e.g (pad e.S e.X e.P))

abbrev Trainer (n D : ℕ) (L Ω : Type*) :=
  Data n D → (Fin n → L) → Ω → (Fin D → ℝ) → L

def EquivariantInLaw {L Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    (ν : Measure Ω) (train : Trainer n D L Ω) : Prop :=
  ∀ (U : Data n D) (Y : Fin n → L) (A : Key D),
    A ∈ Matrix.orthogonalGroup (Fin D) ℝ →
    ∀ (q : ℕ) (v : Fin q → Fin D → ℝ),
      ν.map (fun ω k => train (U * A) Y ω (v k ᵥ* A)) =
        ν.map (fun ω k => train U Y ω (v k))

def answers {Q L : Type*} (strategy : List L → Q) (h : Q → L) : ℕ → List L
  | 0 => []
  | k + 1 => answers strategy h k ++ [h (strategy (answers strategy h k))]

theorem mul_transpose_of_orthogonal {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) : A * Aᵀ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hA
  simpa [Matrix.star_eq_conjTranspose] using h

theorem abs_entry_le_one {A : Key D} (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (i j : Fin D) : |A i j| ≤ 1 := by
  have h := congrFun (congrFun (mul_transpose_of_orthogonal hA) i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hle : A i j * A i j ≤ ∑ k, A i k * A i k :=
    Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [h] at hle
  exact abs_le_one_iff_mul_self_le_one.mpr hle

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

noncomputable def haarOrthogonal (D : ℕ) : Measure (Matrix.orthogonalGroup (Fin D) ℝ) :=
  Measure.haarMeasure ⊤

noncomputable def haarKey (D : ℕ) : Measure (Key D) :=
  (haarOrthogonal D).map Subtype.val

theorem gram_encrypt (U : Data n D) {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    gram (encrypt U A) = gram U := by
  sorry

theorem exists_orthogonal_of_gram_eq (U V : Data n D) (h : gram U = gram V) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin D) ℝ, V = U * R := by
  sorry

theorem haarKey_law_encrypt_eq_of_gram_eq (U V : Data n D) (h : gram U = gram V) :
    (haarKey D).map (encrypt U) = (haarKey D).map (encrypt V) := by
  sorry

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

theorem nonidentifiable_H0 {ε : ℝ} (hε : 0 ≤ ε) (Z : Data n D) {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) (S : Finset (Fin D)) :
    ∃ e : Explanation n D ε,
      e.S = S ∧ e.A = A ∧ HEq e.X (signalPart S (Z * Aᵀ)) ∧ e.ciphertext = Z := by
  sorry

theorem nonidentifiable_H1 {ε : ℝ} (hε : 0 ≤ ε) (U₀ : Data n D) (hU₀ : InBox U₀)
    {A₀ : Key D} (hA₀ : A₀ ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (σ : Equiv.Perm (Fin D)) (S : Finset (Fin D)) :
    ∃ e : Explanation n D ε,
      e.S = S ∧ e.InBox ∧
      HEq e.X (signalPart S (U₀.submatrix id σ)) ∧
      e.ciphertext = encrypt U₀ A₀ := by
  sorry

theorem card_signal_sets_1176 :
    (Finset.univ.filter
      (fun S : Finset (Fin 1176) => S.Nonempty ∧ S ≠ Finset.univ)).card =
      2 ^ 1176 - 2 := by
  sorry

theorem perturbation_floor {ε : ℝ} (v u' : Fin D → ℝ)
    (h : ∀ j, |v j - u' j| ≤ ε) :
    ∃ g : Perturbation D, BoundedBy ε g ∧ g u' = v := by
  sorry

theorem oracle_law_key_independent {L Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] {ν : Measure Ω} {train : Trainer n D L Ω}
    (hT : EquivariantInLaw ν train) (U : Data n D) (Y : Fin n → L)
    {A A' : Key D} (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hA' : A' ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (q : ℕ) (v : Fin q → Fin D → ℝ) :
    ν.map (fun ω k => train (U * A) Y ω (v k ᵥ* A)) =
      ν.map (fun ω k => train (U * A') Y ω (v k ᵥ* A')) := by
  sorry

theorem ncard_answers_le {Q L : Type*} [Fintype L] (strategy : List L → Q)
    (q : ℕ) :
    (Set.range (fun h : Q → L => answers strategy h q)).ncard ≤
      Fintype.card L ^ q := by
  sorry

end Tensorlock
