/-
Algebra layer: T1 (Gram leak), T5 (non-identifiability, classes H0 and H1),
T6 (counting), T7 (perturbation floor).
-/
import Tensorlock.Basic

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
