/-
Tensorlock security statements: basic definitions.

Rows are examples and columns are coordinates, as in the manuscript
(`Z = U A`).  All matrices are over `ℝ`; floating-point behaviour is outside
this model.
-/
import Mathlib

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
