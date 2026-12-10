/-
Probability layer: T3 (Haar invariance) and T4 (simulation: the ciphertext law
is a function of the Gram matrix).
-/
import Tensorlock.Geometry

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
