/-
# The relative modular operator, finite-dimensional model

Rung B.  In the matrix model of Tomita–Takesaki the Hilbert space is `Mₙ(𝕜)`
with the Hilbert–Schmidt inner product `⟨x, y⟩ = Tr (x† y)`, the algebra acts
by left multiplication and its commutant by right multiplication.  For states
`ρ`, `σ` the relative modular operator is

  `Δ_{σ|ρ} y = σ · y · ρ⁻¹`

which factors as `L_σ ∘ R_{ρ⁻¹}` — a commuting pair — so its logarithm is
`L_{log σ} - R_{log ρ}`.

The theorem below is that Araki's expectation `-⟨Ψ, log Δ Ψ⟩` **is** Umegaki's
relative entropy, for any `Ψ` squaring to `ρ` in both orders.  Taking `Ψ` to
be the positive square root recovers the usual statement, but nothing here
needs the square root to be constructed.

What is proved: the factorisation commutes, and the expectation identity.
What is *not* proved: that `logRelModular` is the continuous-functional-calculus
logarithm of `relModular`.  That needs the functional calculus on a commuting
pair and is not yet done — the definition is taken as the model here.
-/

import AqftAbuse.RelativeEntropy

namespace AqftAbuse

open Matrix Finset
open scoped ComplexOrder

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Hilbert–Schmidt inner product on matrices. -/
noncomputable def hsInner (x y : Matrix n n 𝕜) : 𝕜 := trace (star x * y)

/-- Left multiplication: the algebra's own action. -/
def lmul (a y : Matrix n n 𝕜) : Matrix n n 𝕜 := a * y

/-- Right multiplication: the commutant's action. -/
def rmul (b y : Matrix n n 𝕜) : Matrix n n 𝕜 := y * b

omit [DecidableEq n] in
/-- **The algebra and its commutant commute.**  This is why the modular
operator factors, and why its logarithm splits into a difference. -/
theorem lmul_rmul_comm (a b y : Matrix n n 𝕜) :
    lmul a (rmul b y) = rmul b (lmul a y) := by
  simp [lmul, rmul, Matrix.mul_assoc]

/-- The relative modular operator of the matrix model. -/
noncomputable def relModular (σ ρ y : Matrix n n 𝕜) : Matrix n n 𝕜 := σ * y * ρ⁻¹

/-- It is the commuting composite `L_σ ∘ R_{ρ⁻¹}`. -/
theorem relModular_eq (σ ρ y : Matrix n n 𝕜) :
    relModular σ ρ y = lmul σ (rmul ρ⁻¹ y) := by
  simp [relModular, lmul, rmul, Matrix.mul_assoc]

/-- The logarithm of the relative modular operator, as `L_{log σ} - R_{log ρ}`. -/
def logRelModular (lσ lρ y : Matrix n n 𝕜) : Matrix n n 𝕜 := lmul lσ y - rmul lρ y

omit [DecidableEq n] in
/-- Left multiplication, paired against `Ψ` in the Hilbert–Schmidt product,
sees `Ψ Ψ†`. -/
theorem hsInner_lmul (Ψ a : Matrix n n 𝕜) :
    hsInner Ψ (lmul a Ψ) = trace (Ψ * star Ψ * a) := by
  rw [hsInner, lmul, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Right multiplication sees `Ψ† Ψ` instead. -/
theorem hsInner_rmul (Ψ b : Matrix n n 𝕜) :
    hsInner Ψ (rmul b Ψ) = trace (star Ψ * Ψ * b) := by
  rw [hsInner, rmul, ← Matrix.mul_assoc]

omit [DecidableEq n] in
/-- **Araki's expectation is Umegaki's relative entropy.**

For `Ψ` squaring to `ρ` in both orders — the positive square root being the
intended case — the modular expectation `-⟨Ψ, log Δ Ψ⟩` is exactly
`Tr (ρ log ρ) - Tr (ρ log σ)`. -/
theorem araki_expectation {Ψ ρ lσ lρ : Matrix n n 𝕜}
    (hΨ₁ : Ψ * star Ψ = ρ) (hΨ₂ : star Ψ * Ψ = ρ) :
    -hsInner Ψ (logRelModular lσ lρ Ψ) = trace (ρ * lρ) - trace (ρ * lσ) := by
  have hsplit : hsInner Ψ (logRelModular lσ lρ Ψ)
      = hsInner Ψ (lmul lσ Ψ) - hsInner Ψ (rmul lρ Ψ) := by
    simp [hsInner, logRelModular, Matrix.mul_sub, Matrix.trace_sub]
  rw [hsplit, hsInner_lmul, hsInner_rmul, hΨ₁, hΨ₂]
  ring

/-- **Araki's relative entropy is non-negative, in the matrix model.**

Combining `araki_expectation` with rung A: the modular expectation
`-⟨Ψ, log Δ_{σ|ρ} Ψ⟩` is non-negative for density matrices. -/
theorem araki_nonneg {ρ σ Ψ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1)
    (hΨ₁ : Ψ * star Ψ = ρ) (hΨ₂ : star Ψ * Ψ = ρ) :
    0 ≤ RCLike.re (-hsInner Ψ
      (logRelModular (hσ.1.cfc Real.log) (hρ.1.cfc Real.log) Ψ)) := by
  rw [araki_expectation hΨ₁ hΨ₂, trace_self_log hρ.1, trace_mul_cfc hρ.1 hσ.1 Real.log]
  have hreassoc : ∑ j, ∑ k, hρ.1.eigenvalues j * Real.log (hσ.1.eigenvalues k)
        * overlap (star (hρ.1.eigenvectorUnitary : Matrix n n 𝕜)
            * (hσ.1.eigenvectorUnitary : Matrix n n 𝕜)) j k
      = ∑ j, ∑ k, overlap (star (hρ.1.eigenvectorUnitary : Matrix n n 𝕜)
            * (hσ.1.eigenvectorUnitary : Matrix n n 𝕜)) j k
          * (hρ.1.eigenvalues j * Real.log (hσ.1.eigenvalues k)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hreassoc, ← RCLike.ofReal_sub, RCLike.ofReal_re]
  exact umegaki_nonneg hρ hσ hρtr hσtr

#print axioms lmul_rmul_comm
#print axioms relModular_eq
#print axioms hsInner_lmul
#print axioms hsInner_rmul
#print axioms araki_expectation
#print axioms araki_nonneg

end AqftAbuse
