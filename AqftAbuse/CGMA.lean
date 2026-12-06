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
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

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

/-! ## The flow condition, and the induced `ℝ`-action

CGMA constrains the modular *involutions*.  BDFS separately consider the
analogous condition on the modular *groups*, and these are genuinely different
demands.  Their tensor-product example has

  `Ĵ_{W_R} = Θ_R ⊗ Θ_R`,  `Δ̂^{it}_{W_R} = U(λ_R(t)) ⊗ U(λ_R(-t))`

with opposite boost parameters in the two factors, and the computation lands on
`𝒜(λ_R(t)𝒪) ⊗ ℬ(λ_R(-t)𝒪) ≠ 𝒜̂(λ_R(t)𝒪)`: "Hence `Δ̂^{it}_{W_R}` does not
satisfy modular covariance."  The `J`-condition survives where the
`Δ`-condition fails, which is why `CGMA` above carries no flow field.

Modular covariance itself is

  `Δ_{W₀}^{it} ℜ(W) Δ_{W₀}^{-it} = ℜ(λ(t) W)`

with `λ(t)` the boost subgroup leaving `W₀` invariant — *given* geometrically.
BDFS's result is that this is a **conclusion**, not an axiom: if the modular
groups' adjoint action merely leaves the family invariant, covariance follows.

So the honest formalisable core is the hypothesis, not the conclusion.  Below,
flow stability induces an `ℝ`-action on the index set, exactly as `stable`
induced `∘`.  What is *not* proved — and cannot be here — is that those
bijections are boosts; that needs `ℝ⁴` and a spectrum condition.  The `2π` in
`Δ^{it} V(ℓ) Δ^{-it} = V(e^{-2πt} ℓ)` needs the translations `V(ℓ)` as well,
and is a theorem of theirs rather than a convention. -/

/-- A CGMA net whose modular *groups* also leave the family invariant. -/
structure CGMAWithFlow (W : Type*) (S : Type*) extends CGMA W S where
  /-- Adjoint action of `Δ_w^{it}`: `flow t w x = Δ_w^{it} x Δ_w^{-it}`. -/
  flow : ℝ → W → S → S
  /-- The flow is trivial at `t = 0`. -/
  flow_zero : ∀ w x, flow 0 w x = x
  /-- One-parameter group law. -/
  flow_add : ∀ s t w x, flow s w (flow t w x) = flow (s + t) w x
  /-- **Flow stability**: the family is invariant under every modular group. -/
  flow_stable : ∀ t w₁ w₂, ∃ w₃, flow t w₁ (alg w₂) = alg w₃

namespace CGMAWithFlow

variable {W S : Type*} (N : CGMAWithFlow W S)

/-- The index-set action induced by the flow, as `circ` was induced by `conj`. -/
noncomputable def act (t : ℝ) (w₁ w₂ : W) : W := (N.flow_stable t w₁ w₂).choose

theorem flow_alg (t : ℝ) (w₁ w₂ : W) :
    N.flow t w₁ (N.toCGMA.alg w₂) = N.toCGMA.alg (N.act t w₁ w₂) :=
  (N.flow_stable t w₁ w₂).choose_spec

/-- The action is pinned down, again by injectivity. -/
theorem act_eq_of_flow {t : ℝ} {w₁ w₂ w₃ : W}
    (h : N.flow t w₁ (N.toCGMA.alg w₂) = N.toCGMA.alg w₃) : N.act t w₁ w₂ = w₃ :=
  N.toCGMA.alg_inj (by rw [← N.flow_alg, h])

@[simp] theorem act_zero (w₁ w₂ : W) : N.act 0 w₁ w₂ = w₂ :=
  N.act_eq_of_flow (N.flow_zero w₁ (N.toCGMA.alg w₂))

/-- **The induced map is an `ℝ`-action on the index set.** -/
theorem act_add (s t : ℝ) (w₁ w₂ : W) :
    N.act s w₁ (N.act t w₁ w₂) = N.act (s + t) w₁ w₂ := by
  refine N.act_eq_of_flow ?_
  rw [← N.flow_alg, ← N.flow_alg, N.flow_add]

/-- Each region and each time give a permutation of the index set, with the
inverse supplied by running the flow backwards. -/
noncomputable def flowPerm (t : ℝ) (w : W) : Equiv.Perm W where
  toFun := N.act t w
  invFun := N.act (-t) w
  left_inv := fun x => by rw [N.act_add]; simp
  right_inv := fun x => by rw [N.act_add]; simp

@[simp] theorem flowPerm_apply (t : ℝ) (w x : W) : N.flowPerm t w x = N.act t w x := rfl

@[simp] theorem flowPerm_symm_apply (t : ℝ) (w x : W) :
    (N.flowPerm t w).symm x = N.act (-t) w x := rfl

theorem act_bijective (t : ℝ) (w : W) : Function.Bijective (N.act t w) :=
  (N.flowPerm t w).bijective

/-- `t ↦ flowPerm t w` is a one-parameter group of permutations: the net-level
statement of `modFlow_add`. -/
theorem flowPerm_add (s t : ℝ) (w : W) :
    (N.flowPerm s w).trans (N.flowPerm t w) = N.flowPerm (t + s) w := by
  ext x
  simp only [Equiv.trans_apply, flowPerm_apply]
  rw [N.act_add]

@[simp] theorem flowPerm_zero (w : W) : N.flowPerm 0 w = Equiv.refl W := by
  ext x; simp

end CGMAWithFlow

/-! ## Condition (3.4): reflections respect causal complementation

BDFS impose, for each `W ∈ 𝒲`,

  `τ_W(W₀)' = τ_W(W₀')`   for all `W₀ ∈ 𝒲`                              (3.4)

with a footnote worth the whole section: *"It is of interest to note that we
shall **derive**, not assume, (3.4) in our examples, hence deduce, not
postulate, locality and Haag duality."*

Here `τ_W` is `circ w` and `'` is `compl`, so (3.4) says each reflection
**commutes with complementation**.  It is stated as a predicate rather than a
structure field because `circ` and `compl` are definitions extracted from the
existential, not data — there is no `N` in scope inside a field declaration. -/

/-- BDFS (3.4): every reflection commutes with causal complementation. -/
def CausalReflections {W S : Type*} (N : CGMAWithCommutant W S) : Prop :=
  ∀ w x, N.compl (N.toCGMA.circ w x) = N.toCGMA.circ w (N.compl x)

namespace CGMAWithCommutant

variable {W S : Type*} (N : CGMAWithCommutant W S)

/-- **Wedges are causally complete**: `W'' = W`, from (3.4) and `circ_circ`. -/
theorem compl_compl (h : CausalReflections N) (w : W) : N.compl (N.compl w) = w := by
  have := h w w
  rw [show N.toCGMA.circ w w = N.compl w from rfl] at this
  rw [this]
  exact N.circ_compl_self w

theorem compl_involutive (h : CausalReflections N) : Function.Involutive N.compl :=
  N.compl_compl h

/-- **The algebras are their own double commutants.**  von Neumann's identity
as a *consequence* of (3.4), not a hypothesis about weak closures. -/
theorem commutant_commutant_alg (h : CausalReflections N) (w : W) :
    N.commutant (N.commutant (N.toCGMA.alg w)) = N.toCGMA.alg w := by
  rw [← N.alg_compl, ← N.alg_compl, N.compl_compl h]

end CGMAWithCommutant

/-! ## The Modular Stability Condition

The deepest thing in the paper, and the cheapest to state.  BDFS:

  **Modular Stability Condition.**  The modular unitaries are contained in the
  group generated by the modular involutions, i.e. `Δ_W^{it} ∈ 𝒥` for all
  `t ∈ ℝ` and `W ∈ 𝒲`.

Why it matters.  Borchers' relation
`Δ_{W₀}^{it} V(ℓ) Δ_{W₀}^{-it} = V(e^{-2πt} ℓ)` is, in their words, *"precisely
the relationship which would result if `Δ_{W₀}^{it}` implemented the subgroup
of boosts leaving the wedge `W₀` invariant"*, and it is **equivalent** to the
spectrum condition.  They then show Borchers (with `±2π`) **already follows**
from modular stability, and that CGMA plus modular stability imply the spectrum
condition — physical stability.

So the `2π` is neither a convention nor an extra axiom: it is what positivity
of the energy looks like algebraically, forced once the flow is required to
live inside the group the involutions generate.

Stated below with the minimality it expresses.  `V(ℓ)` and the `2π` itself need
translations and `ℝ⁴`, which this setting deliberately lacks. -/

namespace CGMA

variable {W S : Type*} (N : CGMA W S)

/-- The adjoint action of `J_w`, as a permutation of the algebras. -/
noncomputable def conjPerm (w : W) : Equiv.Perm S :=
  (N.conj_involutive w).toPerm (N.conj w)

@[simp] theorem conjPerm_apply (w : W) (x : S) : N.conjPerm w x = N.conj w x := rfl

/-- `𝒥`, the group generated by the modular involutions. -/
noncomputable def involutionGroup : Subgroup (Equiv.Perm S) :=
  Subgroup.closure (Set.range N.conjPerm)

theorem conjPerm_mem_involutionGroup (w : W) : N.conjPerm w ∈ N.involutionGroup :=
  Subgroup.subset_closure ⟨w, rfl⟩

end CGMA

namespace CGMAWithFlow

variable {W S : Type*} (N : CGMAWithFlow W S)

/-- The adjoint action of `Δ_w^{it}`, as a permutation of the algebras. -/
noncomputable def flowPermS (t : ℝ) (w : W) : Equiv.Perm S where
  toFun := N.flow t w
  invFun := N.flow (-t) w
  left_inv := fun x => by rw [N.flow_add]; simp [N.flow_zero]
  right_inv := fun x => by rw [N.flow_add]; simp [N.flow_zero]

@[simp] theorem flowPermS_apply (t : ℝ) (w : W) (x : S) :
    N.flowPermS t w x = N.flow t w x := rfl

/-- **The Modular Stability Condition**: `Δ_W^{it} ∈ 𝒥`. -/
def ModularStability : Prop :=
  ∀ t w, N.flowPermS t w ∈ N.toCGMA.involutionGroup

/-- Each modular unitary is a finite product of modular involutions. -/
theorem flowPermS_mem_closure (h : N.ModularStability) (t : ℝ) (w : W) :
    N.flowPermS t w ∈ Subgroup.closure (Set.range N.toCGMA.conjPerm) := h t w

/-- **Minimality.**  Under modular stability the involutions already generate
everything: adjoining the modular unitaries enlarges nothing.  BDFS's "the
group generated by the modular unitaries and the modular conjugations … is
minimal in a certain sense". -/
theorem closure_union_eq_involutionGroup (h : N.ModularStability) :
    Subgroup.closure
        (Set.range N.toCGMA.conjPerm ∪ Set.range fun p : ℝ × W => N.flowPermS p.1 p.2)
      = N.toCGMA.involutionGroup := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono Set.subset_union_left)
  rintro g (⟨w, rfl⟩ | ⟨⟨t, w⟩, rfl⟩)
  · exact N.toCGMA.conjPerm_mem_involutionGroup w
  · exact h t w

end CGMAWithFlow

/-! ## The index set is an involutory rack, not a quandle

I first guessed the induced operation made the index set "quandle-like, a
symmetric space".  That is wrong, and wrong in an informative way.

A quandle needs three things: `x ▷ (x ▷ y) = y` (here `circ_circ`), right
invertibility (here `circ_left_bijective`), **self-distributivity**, and
**idempotency** `x ▷ x = x`.

*Idempotency fails.*  `alg_circ_self` already says `W ∘ W` carries the
*commutant*, so `W ∘ W = W` would force `ℜ(W)' = ℜ(W)` — an algebra equal to
its own commutant.  For a factor that means the trivial one.  So the failure of
idempotency is exactly wedge duality, and it is not repairable.

*Self-distributivity holds*, but not from the CGMA alone.  It needs the
covariance of the modular involutions,

  `J_{W₁ ∘ W₂} = J_{W₁} J_{W₂} J_{W₁}`

which is Tomita–Takesaki plus the fact that `J` fixes `Ω` — a genuinely extra
input, stated here as a predicate rather than smuggled in.

Self-distributive + right invertible is a **rack**; with `circ_circ` it is an
*involutory* rack.  Not a quandle.  The missing axiom is precisely the one the
commutant obstructs. -/

namespace CGMA

variable {W S : Type*} (N : CGMA W S)

/-- **Covariance of the modular involutions**: `J_{w₁ ∘ w₂} = J_{w₁} J_{w₂} J_{w₁}`.

Not implied by the CGMA, which constrains only the family of algebras.  This is
the modular involution of a conjugated algebra being the conjugated modular
involution, which holds because `J` fixes the reference vector. -/
def CovariantInvolutions : Prop :=
  ∀ w₁ w₂ x, N.conj (N.circ w₁ w₂) x = N.conj w₁ (N.conj w₂ (N.conj w₁ x))

/-- **Self-distributivity.**  Under covariance the index operation is
self-distributive, so `(W, ∘)` is a rack.

The whole proof is the two `J_{w₁}`s meeting in the middle and cancelling. -/
theorem circ_self_distrib (h : N.CovariantInvolutions) (w₁ w₂ w₃ : W) :
    N.circ (N.circ w₁ w₂) (N.circ w₁ w₃) = N.circ w₁ (N.circ w₂ w₃) := by
  refine N.circ_eq_of_conj ?_
  rw [h w₁ w₂ (N.alg (N.circ w₁ w₃)), ← N.conj_alg w₁ w₃,
    N.conj_involutive w₁ (N.alg w₃), N.conj_alg w₂ w₃]
  exact N.conj_alg w₁ (N.circ w₂ w₃)

end CGMA

namespace CGMAWithCommutant

variable {W S : Type*} (N : CGMAWithCommutant W S)

/-- **Idempotency holds exactly when an algebra is its own commutant.**

So `(W, ∘)` is a rack but never a quandle for a nontrivial net: `W ∘ W = W`
would force `ℜ(W)' = ℜ(W)`.  The missing quandle axiom is precisely what wedge
duality obstructs. -/
theorem circ_self_eq_iff (w : W) :
    N.toCGMA.circ w w = w ↔ N.commutant (N.toCGMA.alg w) = N.toCGMA.alg w := by
  constructor
  · intro hw
    rw [← N.alg_circ_self w, hw]
  · intro hc
    exact N.toCGMA.alg_inj (by rw [N.alg_circ_self w, hc])

end CGMAWithCommutant

#print axioms CGMA.conj_alg
#print axioms CGMA.circ_eq_of_conj
#print axioms CGMA.circ_circ
#print axioms CGMA.circ_left_bijective
#print axioms CGMA.circ_left_cancel
#print axioms CGMAWithCommutant.alg_circ_self
#print axioms CGMAWithCommutant.alg_compl
#print axioms CGMAWithCommutant.circ_compl_self
#print axioms CGMAWithFlow.flow_alg
#print axioms CGMAWithFlow.act_zero
#print axioms CGMAWithFlow.act_add
#print axioms CGMAWithFlow.act_bijective
#print axioms CGMAWithFlow.flowPerm_add
#print axioms CGMAWithFlow.flowPerm_zero
#print axioms CGMAWithCommutant.compl_compl
#print axioms CGMAWithCommutant.commutant_commutant_alg
#print axioms CGMA.conjPerm_mem_involutionGroup
#print axioms CGMAWithFlow.flowPermS_mem_closure
#print axioms CGMAWithFlow.closure_union_eq_involutionGroup
#print axioms CGMA.circ_self_distrib
#print axioms CGMAWithCommutant.circ_self_eq_iff

end AqftAbuse
