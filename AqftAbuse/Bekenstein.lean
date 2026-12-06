/-
# The Bekenstein bound is positivity of relative entropy

Casini (2008): the version of the Bekenstein bound that makes sense in QFT is

  `ΔS ≤ ΔK`

where `K = -log σ` is the modular Hamiltonian of the **vacuum** `σ`, and both
sides are vacuum-subtracted: `ΔS = S(ρ) - S(σ)`, `ΔK = ⟨K⟩_ρ - ⟨K⟩_σ`.  The
bound is not an extra physical input.  `⟨K⟩_σ = S(σ)`, so

  `ΔK - ΔS = ⟨K⟩_ρ - S(ρ) = S(ρ‖σ)`

and the bound *is* `S(ρ‖σ) ≥ 0`, which `RelativeEntropy.lean` already proves
from `log x ≤ x - 1`.

This file is the matrix case.  Nothing here survives to Type III as stated —
`S(ρ)`, `S(σ)` and `⟨K⟩` are separately infinite there — but the combination
`ΔK - ΔS` is the relative entropy, which does.  That is the content of
"the vacuum is the reference": only the subtracted quantity is meaningful.
-/

import AqftAbuse.RelativeEntropy

namespace AqftAbuse

open Matrix Finset Unitary
open scoped ComplexOrder

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Von Neumann entropy `S(ρ) = -Tr ρ log ρ`, in spectral form. -/
noncomputable def vnEntropy {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) : ℝ :=
  -∑ j, hρ.eigenvalues j * Real.log (hρ.eigenvalues j)

/-- The **modular Hamiltonian** `K_σ = -log σ` of the reference state. -/
noncomputable def modHam {σ : Matrix n n 𝕜} (hσ : σ.IsHermitian) : Matrix n n 𝕜 :=
  -hσ.cfc Real.log

/-- Expectation `⟨K⟩_ρ = Re Tr (ρ K)`. -/
noncomputable def expect (ρ K : Matrix n n 𝕜) : ℝ := RCLike.re (trace (ρ * K))

/-- **The vacuum's modular energy is its own entropy**: `⟨K_σ⟩_σ = S(σ)`.

This is the identity that makes the subtraction work. -/
theorem expect_modHam_self {σ : Matrix n n 𝕜} (hσ : σ.IsHermitian) :
    expect σ (modHam hσ) = vnEntropy hσ := by
  rw [expect, modHam, mul_neg, trace_neg, trace_self_log hσ, map_neg,
    RCLike.ofReal_re, vnEntropy]

/-- Relative entropy in "free energy" form: `S(ρ‖σ) = ⟨K_σ⟩_ρ - S(ρ)`. -/
noncomputable def relEntropy {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) : ℝ :=
  expect ρ (modHam hσ) - vnEntropy hρ

/-- It is the usual `Re Tr ρ (log ρ - log σ)`. -/
theorem relEntropy_eq_trace {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    relEntropy hρ hσ
      = RCLike.re (trace (ρ * (hρ.cfc Real.log - hσ.cfc Real.log))) := by
  rw [relEntropy, expect, modHam, vnEntropy, mul_sub, trace_sub, map_sub,
    trace_self_log hρ, RCLike.ofReal_re, mul_neg, trace_neg, map_neg]
  ring

/-- A state has zero entropy relative to itself. -/
theorem relEntropy_self {σ : Matrix n n 𝕜} (hσ : σ.IsHermitian) :
    relEntropy hσ hσ = 0 := by
  rw [relEntropy, expect_modHam_self, sub_self]

/-- **Positivity**, restated for `relEntropy`. -/
theorem relEntropy_nonneg {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    0 ≤ relEntropy hρ.1 hσ.1 := by
  have h := umegaki_nonneg hρ hσ hρtr hσtr
  have hexp : expect ρ (modHam hσ.1)
      = -∑ j, ∑ k, overlap (star (hρ.1.eigenvectorUnitary : Matrix n n 𝕜)
                * (hσ.1.eigenvectorUnitary : Matrix n n 𝕜)) j k
              * (hρ.1.eigenvalues j * Real.log (hσ.1.eigenvalues k)) := by
    rw [expect, modHam, mul_neg, trace_neg, trace_mul_cfc hρ.1 hσ.1 Real.log,
      map_neg, RCLike.ofReal_re]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [relEntropy, hexp, vnEntropy]
  linarith

/-- **The Bekenstein bound, in Casini's form.**

`S(ρ) - S(σ) ≤ ⟨K_σ⟩_ρ - ⟨K_σ⟩_σ`: the entropy an excitation carries above
the vacuum is bounded by the modular energy it carries above the vacuum. -/
theorem bekenstein_bound {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    vnEntropy hρ.1 - vnEntropy hσ.1
      ≤ expect ρ (modHam hσ.1) - expect σ (modHam hσ.1) := by
  have h := relEntropy_nonneg hρ hσ hρtr hσtr
  rw [relEntropy] at h
  rw [expect_modHam_self]
  linarith

/-- **The gap in the bound is exactly the relative entropy.**

Not merely implied by positivity: `ΔK - ΔS = S(ρ‖σ)` as an identity, with no
positivity or normalisation hypothesis at all. -/
theorem bekenstein_gap {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    (expect ρ (modHam hσ) - expect σ (modHam hσ))
        - (vnEntropy hρ - vnEntropy hσ) = relEntropy hρ hσ := by
  rw [expect_modHam_self, relEntropy]
  ring

#print axioms expect_modHam_self
#print axioms relEntropy_eq_trace
#print axioms relEntropy_self
#print axioms relEntropy_nonneg
#print axioms bekenstein_bound
#print axioms bekenstein_gap

end AqftAbuse
