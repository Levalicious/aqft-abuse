/-
# The Condition of Geometric Modular Action

Buchholz–Dreyer–Florig–Summers, *Geometric modular action and spacetime
symmetry groups* (math-ph/9805026).  Their condition, verbatim in content:

  the collection of algebras `ℜ` is stable under the adjoint action of the
  modular involution `J_W` of `(ℜ(W), Ω)`, for all `W ∈ 𝒲`; that is, for every
  pair `W₁, W₂ ∈ 𝒲` there is some `W₁ ∘ W₂ ∈ 𝒲` with

  `J_{W₁} ℜ(W₂) J_{W₁} = ℜ(W₁ ∘ W₂)`

What is striking is the hypothesis list.  No manifold, no metric, no Lorentz
group.  BDFS even weaken the usual net axiom: the index `(I, ≤)` need only be
a **partially ordered set** rather than a directed one, with `i ↦ 𝒜ᵢ` an
order-preserving bijection.  A causal set — a locally finite poset — qualifies.

So the geometry is not assumed and then shown to drive the modular flow.  It
runs the other way: the single reference state `Ω` gives every region its own
involution, and those involutions **multiply the index set**.  `∘` is the
geometry.

This file formalises exactly that combinatorial core, and derives the two laws
that follow from it.  It deliberately does *not* model von Neumann algebras:
`S` is an opaque type of algebras and `conj w` an opaque involution, because
every step below needs only involutivity and injectivity.  Carrying Hilbert
spaces here would add hypotheses the theorems never use.
-/

import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Equiv.Basic

namespace AqftAbuse

/-- A net of algebras satisfying the Condition of Geometric Modular Action.

`W` indexes regions, `S` is whatever algebras live in.  `conj w` is the adjoint
action `x ↦ J_w x J_w` of the modular involution attached to region `w` by the
reference state. -/
structure CGMA (W : Type*) (S : Type*) where
  /-- The net: one algebra per region. -/
  alg : W → S
  /-- Distinct regions carry distinct algebras.  This is BDFS's requirement
  that `i ↦ 𝒜ᵢ` be an order-preserving *bijection*; anything else "would
  involve some kind of redundancy". -/
  alg_inj : Function.Injective alg
  /-- The adjoint action of the modular involution `J_w`. -/
  conj : W → S → S
  /-- `J_w² = 1`, so its adjoint action is an involution. -/
  conj_involutive : ∀ w, Function.Involutive (conj w)
  /-- **The condition itself**: the family is stable under every `J_w`. -/
  stable : ∀ w₁ w₂, ∃ w₃, conj w₁ (alg w₂) = alg w₃

namespace CGMA

variable {W S : Type*} (N : CGMA W S)

/-- The operation the condition induces on the index set.  Existence is the
CGMA; uniqueness is `alg_inj`. -/
noncomputable def circ (w₁ w₂ : W) : W := (N.stable w₁ w₂).choose

/-- Defining property of `∘`: `J_{w₁} ℜ(w₂) J_{w₁} = ℜ(w₁ ∘ w₂)`. -/
theorem conj_alg (w₁ w₂ : W) : N.conj w₁ (N.alg w₂) = N.alg (N.circ w₁ w₂) :=
  (N.stable w₁ w₂).choose_spec

/-- `∘` is determined by the condition: anything behaving like `w₁ ∘ w₂` *is*
`w₁ ∘ w₂`.  This is where injectivity earns its place. -/
theorem circ_eq_of_conj {w₁ w₂ w₃ : W} (h : N.conj w₁ (N.alg w₂) = N.alg w₃) :
    N.circ w₁ w₂ = w₃ :=
  N.alg_inj (by rw [← N.conj_alg, h])

/-- **Each region's involution is an involution of the index set.**

`w₁ ∘ (w₁ ∘ w₂) = w₂`.  Nothing geometric went in: only `J² = 1` and the fact
that distinct regions have distinct algebras. -/
theorem circ_circ (w₁ w₂ : W) : N.circ w₁ (N.circ w₁ w₂) = w₂ := by
  refine N.circ_eq_of_conj ?_
  rw [← N.conj_alg, N.conj_involutive w₁]

/-- Hence left composition by any region is involutive. -/
theorem circ_left_involutive (w : W) : Function.Involutive (N.circ w) :=
  N.circ_circ w

/-- **Every region acts on the index set as a reflection**: an involutive
bijection.  A family of involutions indexed by the set they act on is the
shape of a symmetric space, and it came out of the modular data alone. -/
theorem circ_left_bijective (w : W) : Function.Bijective (N.circ w) :=
  (N.circ_left_involutive w).bijective

/-- That reflection, packaged as an equivalence. -/
noncomputable def reflection (w : W) : Equiv.Perm W :=
  (N.circ_left_involutive w).toPerm (N.circ w)

@[simp] theorem reflection_apply (w x : W) : N.reflection w x = N.circ w x := rfl

@[simp] theorem reflection_symm (w : W) : (N.reflection w).symm = N.reflection w :=
  rfl

/-- `∘` is left-cancellative, so a region's reflection loses no information. -/
theorem circ_left_injective (w : W) : Function.Injective (N.circ w) :=
  (N.circ_left_bijective w).injective

theorem circ_left_cancel {w x y : W} (h : N.circ w x = N.circ w y) : x = y :=
  N.circ_left_injective w h

end CGMA

/-! ## The diagonal: causal complementation

Tomita–Takesaki gives `J_W ℜ(W) J_W = ℜ(W)'`.  Feeding the diagonal of the
CGMA that one extra fact makes `W ∘ W` the region whose algebra is the
commutant — which is wedge duality, `W ∘ W = W'`.

This is the net-level form of `modConj_lmul_modConj` in `Polar.lean`, where
`J y = y†` and `J L_a J = R_{a†}` is exactly `J 𝒜 J = 𝒜'` for a single
algebra. -/

/-- A CGMA net together with Tomita's identification of the conjugated algebra
on the diagonal. -/
structure CGMAWithCommutant (W : Type*) (S : Type*) extends CGMA W S where
  /-- Taking commutants. -/
  commutant : S → S
  /-- **Tomita–Takesaki on the diagonal**: `J_W ℜ(W) J_W = ℜ(W)'`. -/
  conj_self : ∀ w, conj w (alg w) = commutant (alg w)

namespace CGMAWithCommutant

variable {W S : Type*} (N : CGMAWithCommutant W S)

/-- **Causal complementation.**  `W ∘ W` is the region carrying the commutant:
wedge duality, read off the diagonal. -/
theorem alg_circ_self (w : W) :
    N.toCGMA.alg (N.toCGMA.circ w w) = N.commutant (N.toCGMA.alg w) := by
  rw [← N.toCGMA.conj_alg, N.conj_self]

/-- The complement operation on indices, `w' := w ∘ w`. -/
noncomputable def compl (w : W) : W := N.toCGMA.circ w w

theorem alg_compl (w : W) :
    N.toCGMA.alg (N.compl w) = N.commutant (N.toCGMA.alg w) :=
  N.alg_circ_self w

/-- **The commutant is reached by a reflection.**  `w'` is the image of `w`
under `w`'s own reflection, so complementation is not extra structure: the
modular involutions already contain it. -/
theorem compl_eq_reflection (w : W) : N.compl w = N.toCGMA.reflection w w := rfl

/-- A region and its complement are exchanged by that reflection. -/
theorem circ_compl_self (w : W) : N.toCGMA.circ w (N.compl w) = w :=
  N.toCGMA.circ_circ w w

end CGMAWithCommutant

#print axioms CGMA.conj_alg
#print axioms CGMA.circ_eq_of_conj
#print axioms CGMA.circ_circ
#print axioms CGMA.circ_left_bijective
#print axioms CGMA.circ_left_cancel
#print axioms CGMAWithCommutant.alg_circ_self
#print axioms CGMAWithCommutant.alg_compl
#print axioms CGMAWithCommutant.circ_compl_self

end AqftAbuse
