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
import Tensorlock.Oracle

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
