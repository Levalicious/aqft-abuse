/-
# Borchers' relation, abstractly

BDFS, Borchers' Relation (5.1.1): for every future-directed lightlike `ℓ` with
`W₀ + ℓ ⊂ W₀`,

  `Δ_{W₀}^{it} V(ℓ) Δ_{W₀}^{-it} = V(e^{-2πt} ℓ)`

and in their words this is *"precisely the relationship which would result if
`Δ_{W₀}^{it}` implemented the subgroup of boosts leaving the wedge `W₀`
invariant"*.  It is **equivalent** to the spectrum condition, and follows from
the Modular Stability Condition — so the `2π` is what positivity of the energy
looks like algebraically.

This file does the abstract half of that.  The translations act on an `ℝ`-module
`L` of displacements, the flow dilates them, and the rate is left as a
**parameter** `rate` rather than written as `-2π`.  The question then has a
sharp form: *what do these axioms force about the rate?*

The answer is `reverse` below.  Running the flow backwards gives another
structure satisfying every axiom with `rate` negated, so **this axiom set
cannot determine the sign of the rate**.  That is not a gap in the
formalisation — it is exactly why BDFS obtain `α ∈ {±2π}` and have to say
"with `±2π` in the exponent on the right-hand side instead of `-2π`".  The
magnitude needs the spectrum condition; the sign is genuinely not there.

What is *not* here: `ℝ⁴`, the light cone, `W₀ + ℓ ⊂ W₀`, and hence any
derivation of `|rate| = 2π`.  The containment condition is dropped entirely —
every statement below is uniform in `ℓ`, which is weaker than BDFS and is
flagged as such.
-/

import AqftAbuse.CGMA
import Mathlib.Analysis.SpecialFunctions.Exp

namespace AqftAbuse

/-- A CGMA net with translations whose conjugates under the modular flow are
rescaled translations: Borchers' relation with the rate left open.

`L` is an `ℝ`-module of displacements.  `V ℓ` is the adjoint action of the
translation unitary `V(ℓ)`.  No cone and no containment condition `W₀ + ℓ ⊂ W₀`
are imposed, so this is weaker than BDFS (5.1.1), which asks only for
future-directed `ℓ` preserving the wedge. -/
structure BorchersScaling (W S L : Type*) [AddCommGroup L] [Module ℝ L]
    extends CGMAWithFlow W S where
  /-- Adjoint action of the translation `V(ℓ)`. -/
  V : L → S → S
  /-- The dilation rate.  BDFS derive `rate = ±2π`; here it is a parameter. -/
  rate : ℝ
  /-- **Borchers' relation**, with `e^{rate·t}` in place of `e^{-2πt}`. -/
  borchers : ∀ (t : ℝ) (w : W) (ℓ : L) (x : S),
    flow t w (V ℓ (flow (-t) w x)) = V (Real.exp (rate * t) • ℓ) x

namespace BorchersScaling

variable {W S L : Type*} [AddCommGroup L] [Module ℝ L] (N : BorchersScaling W S L)

/-- **A zero rate means the flow commutes with every translation.**

So the rate is exactly the obstruction to the modular flow leaving the
translations alone; it is not bookkeeping. -/
theorem flow_comm_V_of_rate_eq_zero (h : N.rate = 0) (t : ℝ) (w : W) (ℓ : L) (x : S) :
    N.flow t w (N.V ℓ (N.flow (-t) w x)) = N.V ℓ x := by
  rw [N.borchers t w ℓ x, h, zero_mul, Real.exp_zero, one_smul]

/-- **The dilation factor is positive for every rate and every time.**

This is the obstruction to pinning the sign down: a condition demanding the
translations stay future-directed is satisfied whatever the sign of `rate`,
because `e^{rate·t} > 0` either way. -/
theorem exp_rate_pos (t : ℝ) : 0 < Real.exp (N.rate * t) := Real.exp_pos _

/-- The dilation factors compose, so the rescaling is an `ℝ`-action on `L`. -/
theorem exp_rate_add (s t : ℝ) :
    Real.exp (N.rate * s) * Real.exp (N.rate * t) = Real.exp (N.rate * (s + t)) := by
  rw [← Real.exp_add, mul_add]

/-- **Reversing the flow negates the rate.**

Every axiom still holds, so the axioms above do not determine `sign rate`.
This is the formal content of BDFS's `α ∈ {±2π}`: the magnitude is forced by
the spectrum condition, the sign is not forced at all. -/
noncomputable def reverse : BorchersScaling W S L where
  toCGMA := N.toCGMA
  flow := fun t w => N.flow (-t) w
  flow_zero := fun w x => by
    show N.flow (-0) w x = x
    rw [neg_zero]; exact N.flow_zero w x
  flow_add := fun s t w x => by
    show N.flow (-s) w (N.flow (-t) w x) = N.flow (-(s + t)) w x
    rw [N.flow_add, show -s + -t = -(s + t) by ring]
  flow_stable := fun t w₁ w₂ => N.flow_stable (-t) w₁ w₂
  V := N.V
  rate := -N.rate
  borchers := fun t w ℓ x => by
    show N.flow (-t) w (N.V ℓ (N.flow (-(-t)) w x)) = N.V (Real.exp (-N.rate * t) • ℓ) x
    rw [N.borchers (-t) w ℓ x, show N.rate * -t = -N.rate * t by ring]

@[simp] theorem reverse_rate : N.reverse.rate = -N.rate := rfl

@[simp] theorem reverse_flow (t : ℝ) (w : W) : N.reverse.flow t w = N.flow (-t) w := rfl

@[simp] theorem reverse_V : N.reverse.V = N.V := rfl

/-- Reversing twice is the identity on the rate: the ambiguity is exactly a
sign, not a larger group. -/
@[simp] theorem reverse_reverse_rate : N.reverse.reverse.rate = N.rate := by
  simp

#print axioms flow_comm_V_of_rate_eq_zero
#print axioms exp_rate_pos
#print axioms exp_rate_add
#print axioms reverse_rate
#print axioms reverse_flow
#print axioms reverse_reverse_rate

end BorchersScaling

end AqftAbuse
