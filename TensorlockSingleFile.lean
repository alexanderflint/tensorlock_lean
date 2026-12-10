/-
Tensorlock security statements: single-file bundle for live.lean-lang.org.

GENERATED FILE.  This is the six files of `lean/Tensorlock/` joined in import
order (Basic, Algebra, Geometry, Probability, Oracle, HaarKey), with the
project-internal imports removed.  Edit the originals, not this file.

Checked locally with Lean v4.37.0-rc2 and the matching Mathlib release.

What to look for after pasting:
* no errors, and no "declaration uses `sorry`" warnings;
* each `#print axioms` line reports exactly
  `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

-- ===================================================================
-- Basic.lean
-- ===================================================================

/-
Tensorlock security statements: basic definitions.

Rows are examples and columns are coordinates, as in the manuscript
(`Z = U A`).  All matrices are over `ℝ`; floating-point behaviour is outside
this model.
-/

namespace Tensorlock

open Matrix

/-- A dataset of `n` examples (rows) with `D` coordinates (columns). -/
abbrev Data (n D : ℕ) := Matrix (Fin n) (Fin D) ℝ

/-- A candidate key: a `D × D` real matrix.  Keys are required to be orthogonal
where that matters, by a hypothesis `A ∈ Matrix.orthogonalGroup (Fin D) ℝ`. -/
abbrev Key (D : ℕ) := Matrix (Fin D) (Fin D) ℝ

variable {n D : ℕ}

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

end Tensorlock

-- ===================================================================
-- Algebra.lean
-- ===================================================================

/-
Algebra layer: T1 (Gram leak), T5 (non-identifiability, classes H0 and H1),
T6 (counting), T7 (perturbation floor).
-/

namespace Tensorlock

open Matrix

variable {n D : ℕ}

/-- An orthogonal key satisfies `A Aᵀ = 1`. -/
theorem mul_transpose_of_orthogonal {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) : A * Aᵀ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hA
  simpa [Matrix.star_eq_conjTranspose] using h

/-- An orthogonal key satisfies `Aᵀ A = 1`. -/
theorem transpose_mul_of_orthogonal {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) : Aᵀ * A = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).mp hA
  simpa [Matrix.star_eq_conjTranspose] using h

/-- **T1.** Encryption with an orthogonal key preserves the Gram matrix. -/
theorem gram_encrypt (U : Data n D) {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    gram (encrypt U A) = gram U := by
  unfold gram encrypt
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,
    mul_transpose_of_orthogonal hA, Matrix.mul_one]

/-- Splitting a dataset into signal and padding columns and padding them back
gives the dataset. -/
theorem pad_signalPart_padPart (S : Finset (Fin D)) (U : Data n D) :
    pad S (signalPart S U) (padPart S U) = U := by
  ext i j
  unfold pad signalPart padPart
  split_ifs <;> rfl

/-- The identity perturbation moves nothing, so it meets every bound `ε ≥ 0`. -/
theorem boundedBy_id {ε : ℝ} (hε : 0 ≤ ε) : BoundedBy ε (id : Perturbation D) := by
  intro u j
  simpa using hε

/-- The identity perturbation leaves a dataset unchanged. -/
theorem perturb_id (U : Data n D) : perturb id U = U := rfl

/-- **T5, class H0.**  For every ciphertext `Z`, every orthogonal key `A`, and
every signal set `S`, there is an explanation of `Z` with that key and that
signal set.  Its plaintext is the `S`-columns of `Z Aᵀ`.  An attacker with no
plaintext knowledge therefore cannot exclude any key, any signal set, or any
plaintext dimension. -/
theorem nonidentifiable_H0 {ε : ℝ} (hε : 0 ≤ ε) (Z : Data n D) {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) (S : Finset (Fin D)) :
    ∃ e : Explanation n D ε,
      e.S = S ∧ e.A = A ∧ HEq e.X (signalPart S (Z * Aᵀ)) ∧ e.ciphertext = Z := by
  refine ⟨⟨S, signalPart S (Z * Aᵀ), padPart S (Z * Aᵀ), id, boundedBy_id hε, A, hA⟩,
    rfl, rfl, HEq.rfl, ?_⟩
  unfold Explanation.ciphertext
  dsimp only
  rw [pad_signalPart_padPart, perturb_id]
  unfold encrypt
  rw [Matrix.mul_assoc, transpose_mul_of_orthogonal hA, Matrix.mul_one]

/-- Reindexing the rows of an orthogonal key by a permutation keeps it
orthogonal. -/
theorem submatrix_perm_orthogonal {A : Key D}
    (hA : A ∈ Matrix.orthogonalGroup (Fin D) ℝ) (σ : Equiv.Perm (Fin D)) :
    A.submatrix σ id ∈ Matrix.orthogonalGroup (Fin D) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h := mul_transpose_of_orthogonal hA
  ext i j
  have hij := congrFun (congrFun h (σ i)) (σ j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [hij]
  simp [σ.injective.eq_iff]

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
  refine ⟨⟨S, signalPart S (U₀.submatrix id σ), padPart S (U₀.submatrix id σ), id,
    boundedBy_id hε, A₀.submatrix σ id, submatrix_perm_orthogonal hA₀ σ⟩,
    rfl, ⟨?_, ?_, ?_⟩, HEq.rfl, ?_⟩
  · intro i j
    exact hU₀ i (σ j.val)
  · intro i j
    exact hU₀ i (σ j.val)
  · dsimp only
    rw [pad_signalPart_padPart, perturb_id]
    intro i j
    exact hU₀ i (σ j)
  · unfold Explanation.ciphertext
    dsimp only
    rw [pad_signalPart_padPart, perturb_id]
    unfold encrypt
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp σ (fun k => U₀ i k * A₀ k j)

/-- **T6.**  The number of nonempty proper signal sets is `2 ^ D - 2`. -/
theorem card_signal_sets (D : ℕ) :
    (Finset.univ.filter
      (fun S : Finset (Fin D) => S.Nonempty ∧ S ≠ Finset.univ)).card = 2 ^ D - 2 := by
  rcases D with _ | D
  · decide
  · have hfilter : Finset.univ.filter
        (fun S : Finset (Fin (D + 1)) => S.Nonempty ∧ S ≠ Finset.univ) =
        Finset.univ \ {∅, Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [← Finset.ne_empty_iff_nonempty]
    have hne : (∅ : Finset (Fin (D + 1))) ≠ Finset.univ :=
      (Finset.univ_nonempty.ne_empty).symm
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      Finset.card_pair hne]

/-- **T6, manuscript form.**  Summing `D.choose d̂` over the candidate plaintext
dimensions `d̂ = 1, …, D - 1` gives `2 ^ D - 2`. -/
theorem sum_choose_proper (D : ℕ) (hD : 1 ≤ D) :
    ∑ k ∈ Finset.Ico 1 D, D.choose k = 2 ^ D - 2 := by
  have h := Nat.sum_range_choose D
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, zero_add] at h
  omega

/-- **T6, the manuscript's example.**  With `D = 1176` there are
`2 ^ 1176 - 2` candidate signal sets. -/
theorem card_signal_sets_1176 :
    (Finset.univ.filter
      (fun S : Finset (Fin 1176) => S.Nonempty ∧ S ≠ Finset.univ)).card =
      2 ^ 1176 - 2 :=
  card_signal_sets 1176

/-- **T7.**  Perturbation floor.  Given a perturbed example `v` (what the key
alone reveals), every `u'` within `ε` of `v` in each coordinate is the
pre-image of `v` under some `ε`-bounded perturbation. -/
theorem perturbation_floor {ε : ℝ} (v u' : Fin D → ℝ)
    (h : ∀ j, |v j - u' j| ≤ ε) :
    ∃ g : Perturbation D, BoundedBy ε g ∧ g u' = v := by
  refine ⟨fun u => u + (v - u'), ?_, ?_⟩
  · intro u j
    simpa using h j
  · ext j
    simp

end Tensorlock

#print axioms Tensorlock.gram_encrypt
#print axioms Tensorlock.nonidentifiable_H0
#print axioms Tensorlock.nonidentifiable_H1
#print axioms Tensorlock.card_signal_sets
#print axioms Tensorlock.sum_choose_proper
#print axioms Tensorlock.card_signal_sets_1176
#print axioms Tensorlock.perturbation_floor

-- ===================================================================
-- Geometry.lean
-- ===================================================================

/-
Geometry layer: T2 (datasets with equal Gram matrices differ by an orthogonal
map).

Proof outline.  View the rows of `U` and `V` as vectors in Euclidean space.
Equal Gram matrices mean equal inner products, so every linear combination of
rows has the same length for `U` as for `V`.  Sending each combination of
`U`-rows to the same combination of `V`-rows is therefore a well-defined
isometry on the span of the `U`-rows.  It extends to an isometry of the whole
space, and the matrix of that isometry is the orthogonal `R`.
-/

namespace Tensorlock

open Matrix
open scoped RealInnerProductSpace

variable {n D : ℕ}

/-- The standard orthonormal basis of `D`-dimensional Euclidean space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin D) ℝ

/-- Row `i` of a dataset, as a vector in Euclidean space. -/
noncomputable def rowVec (U : Data n D) (i : Fin n) : EuclideanSpace ℝ (Fin D) :=
  ∑ j, U i j • 𝔟 j

/-- The `j`-th coordinate of a row vector is the matrix entry. -/
theorem inner_basis_rowVec (U : Data n D) (i : Fin n) (j : Fin D) :
    ⟪𝔟 j, rowVec U i⟫ = U i j :=
  (𝔟).orthonormal.inner_right_fintype _ _

/-- Inner products of row vectors are the entries of the Gram matrix. -/
theorem inner_rowVec (U : Data n D) (i k : Fin n) :
    ⟪rowVec U i, rowVec U k⟫ = gram U i k := by
  unfold rowVec gram
  rw [(𝔟).orthonormal.inner_sum]
  simp [Matrix.mul_apply]

/-- The linear combination of the rows of `U` with coefficients `c`. -/
noncomputable def comb (U : Data n D) : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
  Fintype.linearCombination ℝ (rowVec U)

theorem comb_apply (U : Data n D) (c : Fin n → ℝ) :
    comb U c = ∑ i, c i • rowVec U i := by
  simp [comb, Fintype.linearCombination_apply]

/-- Row `i` is the combination with coefficient `1` at `i` and `0` elsewhere. -/
theorem comb_single (U : Data n D) (i : Fin n) :
    comb U (Pi.single i 1) = rowVec U i := by
  classical
  simp [comb_apply, Pi.single_apply]

/-- The squared length of a combination of rows is determined by the Gram
matrix. -/
theorem inner_comb_self (U : Data n D) (c : Fin n → ℝ) :
    ⟪comb U c, comb U c⟫ = ∑ i, c i * ∑ k, c k * gram U k i := by
  simp only [comb_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_rowVec]
  simp

/-- Datasets with the same Gram matrix give combinations of the same length. -/
theorem norm_comb_eq {U V : Data n D} (h : gram U = gram V) (c : Fin n → ℝ) :
    ‖comb U c‖ = ‖comb V c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_comb_self, inner_comb_self, h]

/-- **T2.**  If two datasets have the same Gram matrix, one is an orthogonal
image of the other. -/
theorem exists_orthogonal_of_gram_eq (U V : Data n D) (h : gram U = gram V) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin D) ℝ, V = U * R := by
  classical
  -- A right inverse `g` of "combine the rows of `U`", on the span of the rows.
  obtain ⟨g, hg⟩ := (comb U).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  have hg' : ∀ x : LinearMap.range (comb U), comb U (g x) = x := by
    intro x
    have := congrArg (fun f => ((f x : LinearMap.range (comb U)) : EuclideanSpace ℝ (Fin D))) hg
    simpa using this
  -- The isometry on the span: combine the rows of `V` with the same coefficients.
  let L : LinearMap.range (comb U) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
    ⟨comb V ∘ₗ g, fun x => by
      show ‖comb V (g x)‖ = ‖x‖
      rw [← norm_comb_eq h, hg']
      rfl⟩
  -- Its extension to the whole space sends each row of `U` to that row of `V`.
  have hT : ∀ i, L.extend (rowVec U i) = rowVec V i := by
    intro i
    have hmem : rowVec U i ∈ LinearMap.range (comb U) := ⟨_, comb_single U i⟩
    have hext : L.extend (rowVec U i) = L ⟨rowVec U i, hmem⟩ :=
      L.extend_apply ⟨_, hmem⟩
    rw [hext]
    show comb V (g ⟨rowVec U i, hmem⟩) = rowVec V i
    rw [← comb_single V i, ← sub_eq_zero, ← map_sub, ← norm_eq_zero,
      ← norm_comb_eq h, map_sub, hg', norm_eq_zero, sub_eq_zero]
    exact (comb_single U i).symm
  refine ⟨Matrix.of fun j k => ⟪𝔟 k, L.extend (𝔟 j)⟫, ?_, ?_⟩
  · -- Orthogonality: the extension preserves inner products of basis vectors.
    rw [Matrix.mem_orthogonalGroup_iff]
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply]
    have hsum : ∑ l, ⟪𝔟 l, L.extend (𝔟 j)⟫ * ⟪𝔟 l, L.extend (𝔟 k)⟫ =
        ⟪L.extend (𝔟 j), L.extend (𝔟 k)⟫ := by
      rw [← (𝔟).sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]
    rw [hsum, LinearIsometry.inner_map_map]
    exact orthonormal_iff_ite.mp (𝔟).orthonormal j k
  · -- The matrix of the extension carries `U` to `V`.
    ext i k
    rw [← inner_basis_rowVec V i k, ← hT i]
    simp only [rowVec, map_sum, map_smul, inner_sum, inner_smul_right, Matrix.mul_apply,
      Matrix.of_apply]

end Tensorlock

#print axioms Tensorlock.exists_orthogonal_of_gram_eq

-- ===================================================================
-- Probability.lean
-- ===================================================================

/-
Probability layer: T3 (Haar invariance) and T4 (simulation: the ciphertext law
is a function of the Gram matrix).
-/

namespace Tensorlock

open Matrix MeasureTheory ProbabilityTheory

variable {n D : ℕ}

/-- The key distribution: a probability measure on `D × D` matrices that is
supported on the orthogonal group and invariant under left multiplication by
orthogonal matrices.  The Haar measure on `O(D)` is the unique such measure;
these theorems use only the three listed properties. -/
structure IsHaarKey (μ : Measure (Key D)) : Prop where
  isProbability : IsProbabilityMeasure μ
  orthogonal : ∀ᵐ A ∂μ, A ∈ Matrix.orthogonalGroup (Fin D) ℝ
  left_invariant : ∀ R ∈ Matrix.orthogonalGroup (Fin D) ℝ,
    μ.map (fun A => R * A) = μ

/-- Matrix multiplication of two measurably varying real matrices is
measurable. -/
theorem measurable_matrix_mul {α : Type*} [MeasurableSpace α] {a b c : ℕ}
    {f : α → Matrix (Fin a) (Fin b) ℝ} {g : α → Matrix (Fin b) (Fin c) ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x * g x) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

/-- Encryption of fixed data is a measurable function of the key. -/
theorem measurable_encrypt (U : Data n D) : Measurable (encrypt U) :=
  measurable_matrix_mul measurable_const measurable_id

/-- **T3.**  Rotating the padded data before encryption does not change the
ciphertext distribution. -/
theorem law_encrypt_mul {μ : Measure (Key D)} (hμ : IsHaarKey μ) (U : Data n D)
    {R : Key D} (hR : R ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    μ.map (encrypt (U * R)) = μ.map (encrypt U) := by
  have hcomp : encrypt (U * R) = encrypt U ∘ fun A => R * A := by
    funext A
    simp only [encrypt, Function.comp_apply, Matrix.mul_assoc]
  have hmul : Measurable fun A : Key D => R * A :=
    measurable_matrix_mul measurable_const measurable_id
  rw [hcomp, ← Measure.map_map (measurable_encrypt U) hmul, hμ.left_invariant R hR]

/-- **T4, fixed data.**  The ciphertext distribution depends on the padded
data only through its Gram matrix. -/
theorem law_encrypt_eq_of_gram_eq {μ : Measure (Key D)} (hμ : IsHaarKey μ)
    (U V : Data n D) (h : gram U = gram V) :
    μ.map (encrypt U) = μ.map (encrypt V) := by
  obtain ⟨R, hR, rfl⟩ := exists_orthogonal_of_gram_eq U V h
  exact (law_encrypt_mul hμ U hR).symm

/-- **T4, random data with labels.**  Let `U` and `V` be two random padded
datasets that always share a Gram matrix, let `Y` be the labels, and let the
key `A` be drawn from the key distribution independently of all three.  Then
the attacker's view `(Z, Y)` has the same distribution under `U` and under
`V`.  No attacker, of any computational power, can tell the two apart. -/
theorem law_view_eq_of_gram_eq {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Key D)} (hμ : IsHaarKey μ)
    {U V : Ω → Data n D} {Y : Ω → L} {A : Ω → Key D}
    (hU : Measurable U) (hV : Measurable V) (hY : Measurable Y)
    (hA : Measurable A) (hAμ : P.map A = μ)
    (hindep : IndepFun (fun ω => (U ω, V ω, Y ω)) A P)
    (hgram : ∀ ω, gram (U ω) = gram (V ω)) :
    P.map (fun ω => (encrypt (U ω) (A ω), Y ω)) =
      P.map (fun ω => (encrypt (V ω) (A ω), Y ω)) := by
  have := hμ.isProbability
  -- The data, the alternative data, and the labels, as one random variable.
  let W : Ω → Data n D × Data n D × L := fun ω => (U ω, V ω, Y ω)
  have hW : Measurable W := hU.prodMk (hV.prodMk hY)
  -- Independence: the joint law of `(W, A)` is a product measure.
  have hjoint : P.map (fun ω => (W ω, A ω)) = (P.map W).prod μ := by
    rw [← hAμ]
    exact (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hA.aemeasurable).mp hindep
  -- The attacker's view under `U` and under `V`, as functions of `(W, A)`.
  let FU : (Data n D × Data n D × L) × Key D → Data n D × L :=
    fun p => (encrypt p.1.1 p.2, p.1.2.2)
  let FV : (Data n D × Data n D × L) × Key D → Data n D × L :=
    fun p => (encrypt p.1.2.1 p.2, p.1.2.2)
  have hFU : Measurable FU :=
    (measurable_matrix_mul measurable_fst.fst measurable_snd).prodMk measurable_fst.snd.snd
  have hFV : Measurable FV :=
    (measurable_matrix_mul measurable_fst.snd.fst measurable_snd).prodMk
      measurable_fst.snd.snd
  have eU : (fun ω => (encrypt (U ω) (A ω), Y ω)) = FU ∘ fun ω => (W ω, A ω) := rfl
  have eV : (fun ω => (encrypt (V ω) (A ω), Y ω)) = FV ∘ fun ω => (W ω, A ω) := rfl
  rw [eU, eV, ← Measure.map_map hFU (hW.prodMk hA), ← Measure.map_map hFV (hW.prodMk hA),
    hjoint]
  -- Compare the two laws on each measurable set, integrating over the key first.
  ext s hs
  rw [Measure.map_apply hFU hs, Measure.map_apply hFV hs, Measure.prod_apply (hFU hs),
    Measure.prod_apply (hFV hs),
    lintegral_map (measurable_measure_prodMk_left (hFU hs)) hW,
    lintegral_map (measurable_measure_prodMk_left (hFV hs)) hW]
  refine lintegral_congr fun ω => ?_
  -- For each outcome, the fixed-data theorem applies.
  have hsec : MeasurableSet ((fun z : Data n D => (z, Y ω)) ⁻¹' s) :=
    (measurable_id.prodMk measurable_const) hs
  have h1 : Prod.mk (W ω) ⁻¹' (FU ⁻¹' s) =
      encrypt (U ω) ⁻¹' ((fun z : Data n D => (z, Y ω)) ⁻¹' s) := rfl
  have h2 : Prod.mk (W ω) ⁻¹' (FV ⁻¹' s) =
      encrypt (V ω) ⁻¹' ((fun z : Data n D => (z, Y ω)) ⁻¹' s) := rfl
  rw [h1, h2, ← Measure.map_apply (measurable_encrypt _) hsec,
    ← Measure.map_apply (measurable_encrypt _) hsec,
    law_encrypt_eq_of_gram_eq hμ _ _ (hgram ω)]

end Tensorlock

#print axioms Tensorlock.law_encrypt_mul
#print axioms Tensorlock.law_encrypt_eq_of_gram_eq
#print axioms Tensorlock.law_view_eq_of_gram_eq

-- ===================================================================
-- Oracle.lean
-- ===================================================================

/-
Oracle layer: T8 (the label oracle does not depend on the key, given
orthogonally equivariant training) and T9 (a label-only oracle reveals at most
`q * log₂ |L|` bits in `q` queries).
-/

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

-- ===================================================================
-- HaarKey.lean
-- ===================================================================

/-
Existence of the key distribution.

`Probability.lean` proves T3 and T4 for any measure satisfying `IsHaarKey`.
This file constructs such a measure: the Haar probability measure on the
orthogonal group, viewed as a measure on matrices.  T3 and T4 therefore hold
for a key distribution that exists.

Outline.  The orthogonal group is a closed and bounded set of matrices, so it
is compact.  A compact topological group carries a Haar measure of total mass
one, which is invariant under left multiplication.  Pushing that measure
forward along the inclusion into matrices gives the key distribution.
-/

namespace Tensorlock

open Matrix MeasureTheory

variable {n D : ℕ}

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

instance instIsProbabilityMeasureHaarOrthogonal :
    IsProbabilityMeasure (haarOrthogonal D) := ⟨by
  have h := Measure.haarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin D) ℝ)))
  simpa [haarOrthogonal] using h⟩

instance instIsMulLeftInvariantHaarOrthogonal :
    (haarOrthogonal D).IsMulLeftInvariant := by
  unfold haarOrthogonal
  infer_instance

/-- The key distribution: the Haar probability measure on `O(D)`, as a measure
on `D × D` matrices. -/
noncomputable def haarKey (D : ℕ) : Measure (Key D) :=
  (haarOrthogonal D).map Subtype.val

/-- The Haar key distribution has the three properties required of a key
distribution. -/
theorem isHaarKey_haarKey (D : ℕ) : IsHaarKey (haarKey D) := by
  have hval : Measurable (Subtype.val : Matrix.orthogonalGroup (Fin D) ℝ → Key D) :=
    measurable_subtypeVal
  refine ⟨(Measure.isProbabilityMeasure_map_iff hval.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · have hmeas : MeasurableSet {A : Key D | A ∈ Matrix.orthogonalGroup (Fin D) ℝ} :=
      (isClosed_unitary (R := Key D)).measurableSet
    exact (ae_map_iff hval.aemeasurable hmeas).mpr (Filter.Eventually.of_forall fun g => g.2)
  · intro R hR
    have hcomm : (fun A : Key D => R * A) ∘ Subtype.val =
        Subtype.val ∘ fun g : Matrix.orthogonalGroup (Fin D) ℝ =>
          (⟨R, hR⟩ : Matrix.orthogonalGroup (Fin D) ℝ) * g := rfl
    have hmul : Measurable fun A : Key D => R * A :=
      measurable_matrix_mul measurable_const measurable_id
    unfold haarKey
    rw [Measure.map_map hmul hval, hcomm,
      ← Measure.map_map hval (measurable_const_mul _), map_mul_left_eq_self]

/-- **Existence.**  A key distribution with the required properties exists in
every dimension. -/
theorem exists_isHaarKey (D : ℕ) : ∃ μ : Measure (Key D), IsHaarKey μ :=
  ⟨haarKey D, isHaarKey_haarKey D⟩

/-- **T3 for the Haar key.** -/
theorem haarKey_law_encrypt_mul (U : Data n D) {R : Key D}
    (hR : R ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    (haarKey D).map (encrypt (U * R)) = (haarKey D).map (encrypt U) :=
  law_encrypt_mul (isHaarKey_haarKey D) U hR

/-- **T4 for the Haar key, fixed data.**  Under a Haar-distributed key, two
datasets with the same Gram matrix give the same ciphertext distribution. -/
theorem haarKey_law_encrypt_eq_of_gram_eq (U V : Data n D) (h : gram U = gram V) :
    (haarKey D).map (encrypt U) = (haarKey D).map (encrypt V) :=
  law_encrypt_eq_of_gram_eq (isHaarKey_haarKey D) U V h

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
      P.map (fun ω => (encrypt (V ω) (A ω), Y ω)) :=
  law_view_eq_of_gram_eq (isHaarKey_haarKey D) hU hV hY hA hAμ hindep hgram

end Tensorlock

#print axioms Tensorlock.isHaarKey_haarKey
#print axioms Tensorlock.exists_isHaarKey
#print axioms Tensorlock.haarKey_law_encrypt_eq_of_gram_eq
#print axioms Tensorlock.haarKey_law_view_eq_of_gram_eq
