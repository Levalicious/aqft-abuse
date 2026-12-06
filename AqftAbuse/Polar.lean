/-
# The square root, polar decomposition, and `J 𝒜 J = 𝒜'`

Everything up to here took `Ψ` with `Ψ Ψ† = Ψ† Ψ = ρ` as a *hypothesis*,
noting that the positive square root was the intended case but that nothing
needed it constructed.  `CFC.sqrt` constructs it, so that hypothesis becomes a
theorem and `araki_nonneg` can be stated about the actual vector.

With `Ψ = ρ^{1/2}` in hand the polar decomposition `S = J Δ^{1/2}` is no longer
blocked, and it comes out startlingly simple.  In the matrix model

  `Δ^{1/2} y = ρ^{1/2} · y · ρ^{-1/2}`   and   `J y = y†`

— the modular conjugation is *just the adjoint*.  `S = J ∘ Δ^{1/2}` is then a
one-line computation.

The last theorem is the other half of Tomita–Takesaki's structure statement.
`J L_a J = R_{a†}`: conjugating by `J` turns left multiplication into right
multiplication, i.e. carries the algebra onto its commutant.  That is `J 𝒜 J
= 𝒜'`, concretely, and in this model it is `star_mul` and nothing else.
-/

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Matrix.Order
import AqftAbuse.ModularFlow

namespace AqftAbuse

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ## The square root is a legitimate `Ψ` -/

/-- The positive square root of a state, serving as the cyclic separating
vector `Ψ`. -/
noncomputable def sqrtState (ρ : Matrix n n 𝕜) : Matrix n n 𝕜 := CFC.sqrt ρ

theorem sqrtState_posSemidef (ρ : Matrix n n 𝕜) : (sqrtState ρ).PosSemidef :=
  (CFC.sqrt_nonneg ρ).posSemidef

/-- `Ψ` is self-adjoint, which is what collapses the two square conditions
into one. -/
theorem star_sqrtState (ρ : Matrix n n 𝕜) : star (sqrtState ρ) = sqrtState ρ := by
  rw [Matrix.star_eq_conjTranspose]
  exact (sqrtState_posSemidef ρ).1

/-- **`Ψ² = ρ`.**  The hypothesis carried through every earlier file is now
discharged. -/
theorem sqrtState_mul_self {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    sqrtState ρ * sqrtState ρ = ρ :=
  CFC.sqrt_mul_sqrt_self ρ hρ.nonneg

theorem sqrtState_mul_star {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    sqrtState ρ * star (sqrtState ρ) = ρ := by
  rw [star_sqrtState]; exact sqrtState_mul_self hρ

theorem star_mul_sqrtState {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    star (sqrtState ρ) * sqrtState ρ = ρ := by
  rw [star_sqrtState]; exact sqrtState_mul_self hρ

/-- **Araki's relative entropy is non-negative, at the actual square root.**

`araki_nonneg` with the hypothesis on `Ψ` discharged rather than assumed. -/
theorem araki_nonneg_sqrt {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    0 ≤ RCLike.re (-hsInner (sqrtState ρ)
      (logRelModular (hσ.1.cfc Real.log) (hρ.1.cfc Real.log) (sqrtState ρ))) :=
  araki_nonneg hρ hσ hρtr hσtr (sqrtState_mul_star hρ) (star_mul_sqrtState hρ)

/-! ## The modular conjugation is the adjoint -/

/-- The modular conjugation `J`.  In the matrix model it is the adjoint. -/
def modConj (y : Matrix n n 𝕜) : Matrix n n 𝕜 := star y

omit [Fintype n] [DecidableEq n] in
theorem modConj_involutive (y : Matrix n n 𝕜) : modConj (modConj y) = y :=
  star_star y

omit [Fintype n] [DecidableEq n] in
/-- `J` is antilinear. -/
theorem modConj_smul (c : 𝕜) (y : Matrix n n 𝕜) :
    modConj (c • y) = (star c) • modConj y := by
  simp [modConj]

/-- `Δ^{1/2}`, the flow at half powers on both sides. -/
noncomputable def modHalf (ρ y : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  flowMap (sqrtState ρ) (sqrtState ρ) y

/-- **Polar decomposition: `S = J Δ^{1/2}`.**

The one structural fact that had been blocked on a matrix square root. -/
theorem tomita_eq_modConj_modHalf (ρ y : Matrix n n 𝕜) :
    tomita (sqrtState ρ) y = modConj (modHalf ρ y) := by
  have hinv : star ((sqrtState ρ)⁻¹) = (sqrtState ρ)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, star_sqrtState]
  rw [modConj, modHalf, flowMap, tomita, star_mul, star_mul, hinv, star_sqrtState,
    Matrix.mul_assoc]

/-! ## `J 𝒜 J = 𝒜'` -/

omit [DecidableEq n] in
/-- **The modular conjugation carries the algebra onto its commutant.**

`J L_a J = R_{a†}`.  Tomita–Takesaki states this as `J 𝒜 J = 𝒜'`; in the
matrix model it is `star_mul` and nothing else. -/
theorem modConj_lmul_modConj (a y : Matrix n n 𝕜) :
    modConj (lmul a (modConj y)) = rmul (star a) y := by
  simp [modConj, lmul, rmul, star_mul]

omit [DecidableEq n] in
/-- And back the other way, so the correspondence is a bijection. -/
theorem modConj_rmul_modConj (b y : Matrix n n 𝕜) :
    modConj (rmul b (modConj y)) = lmul (star b) y := by
  simp [modConj, lmul, rmul, star_mul]

#print axioms sqrtState_posSemidef
#print axioms star_sqrtState
#print axioms sqrtState_mul_self
#print axioms araki_nonneg_sqrt
#print axioms modConj_involutive
#print axioms modConj_smul
#print axioms tomita_eq_modConj_modHalf
#print axioms modConj_lmul_modConj
#print axioms modConj_rmul_modConj

end AqftAbuse
