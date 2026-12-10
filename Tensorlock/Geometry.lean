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
import Tensorlock.Algebra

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
