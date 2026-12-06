/-
# The Tomita operator, matrix model

`S_Ψ` is the antilinear operator determined by `S_Ψ (a Ψ) = a† Ψ` for every `a`
in the algebra.  In the matrix model the algebra acts by left multiplication,
so every vector `y` is `a Ψ` with `a = y Ψ⁻¹`, and the definition is forced:

  `S_Ψ y = (Ψ†)⁻¹ · y† · Ψ`

That formula is taken as the definition here and the defining property is then
*proved* (`tomita_apply`), rather than the other way round — which is what
makes this honest: the characterisation is a theorem, not an assumption.

The payoff is `Δ = S†S` made concrete.  Pairing `S` with itself in the
Hilbert–Schmidt product produces exactly the relative modular operator built
in `Modular.lean`:

  `⟨S x, S y⟩ = ⟨y, Δ_{ΨΨ† | Ψ†Ψ} x⟩`

When `Ψ` is normal with `ΨΨ† = Ψ†Ψ = ρ` — the square-root case — this is
`⟨y, Δ x⟩` with `Δ y = ρ y ρ⁻¹`, the operator whose logarithm gave Umegaki.

Notably that identity needs no invertibility hypothesis: it is an identity
between the formulas, holding even where `Ψ⁻¹` is mathlib's junk value.  Only
the *characterisation* `S (aΨ) = a†Ψ` and the involution need `Ψ` invertible.
-/

import AqftAbuse.ModularSpectrum

namespace AqftAbuse

open Matrix Finset

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Tomita operator of a cyclic separating vector `Ψ`. -/
noncomputable def tomita (Ψ y : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (star Ψ)⁻¹ * star y * Ψ

/-- **The defining property.**  `S_Ψ (a Ψ) = a† Ψ`, for every `a`.

This is a theorem about the formula above, not a hypothesis. -/
theorem tomita_apply {Ψ : Matrix n n 𝕜} (hΨ : IsUnit (star Ψ).det) (a : Matrix n n 𝕜) :
    tomita Ψ (a * Ψ) = star a * Ψ := by
  rw [tomita, star_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hΨ,
    Matrix.one_mul]

/-- `S_Ψ` is antilinear. -/
theorem tomita_smul (Ψ : Matrix n n 𝕜) (c : 𝕜) (y : Matrix n n 𝕜) :
    tomita Ψ (c • y) = (star c) • tomita Ψ y := by
  simp [tomita]

/-- `S_Ψ` is additive. -/
theorem tomita_add (Ψ y z : Matrix n n 𝕜) :
    tomita Ψ (y + z) = tomita Ψ y + tomita Ψ z := by
  simp [tomita, Matrix.mul_add, Matrix.add_mul]

/-- `S_Ψ` is an involution: `S² = 1`. -/
theorem tomita_involutive {Ψ : Matrix n n 𝕜}
    (hΨ : IsUnit Ψ.det) (hΨ' : IsUnit (star Ψ).det) (y : Matrix n n 𝕜) :
    tomita Ψ (tomita Ψ y) = y := by
  have hstar : star ((star Ψ)⁻¹) = Ψ⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  simp only [tomita, star_mul, star_star, hstar]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hΨ',
    Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hΨ, Matrix.mul_one]

/-- **`Δ = S†S`, concretely.**

Pairing the Tomita operator with itself in the Hilbert–Schmidt product
produces the relative modular operator of `Modular.lean`, with `ΨΨ†` on the
left and `Ψ†Ψ` on the right. -/
theorem hsInner_tomita_tomita (Ψ x y : Matrix n n 𝕜) :
    hsInner (tomita Ψ x) (tomita Ψ y)
      = hsInner y (relModular (Ψ * star Ψ) (star Ψ * Ψ) x) := by
  have hstar : star ((star Ψ)⁻¹) = Ψ⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  have hinv : (star Ψ * Ψ)⁻¹ = Ψ⁻¹ * (star Ψ)⁻¹ := by
    rw [Matrix.mul_inv_rev]
  simp only [hsInner, tomita, relModular, star_mul, star_star, hstar, hinv]
  have hL : star Ψ * (x * Ψ⁻¹) * ((star Ψ)⁻¹ * star y * Ψ)
      = (star Ψ * x * Ψ⁻¹ * (star Ψ)⁻¹ * star y) * Ψ := by noncomm_ring
  rw [hL, Matrix.trace_mul_comm]
  have hM : Ψ * (star Ψ * x * Ψ⁻¹ * (star Ψ)⁻¹ * star y)
      = (Ψ * star Ψ * x * (Ψ⁻¹ * (star Ψ)⁻¹)) * star y := by noncomm_ring
  rw [hM, Matrix.trace_mul_comm]

#print axioms tomita_apply
#print axioms tomita_smul
#print axioms tomita_add
#print axioms tomita_involutive
#print axioms hsInner_tomita_tomita

end AqftAbuse
