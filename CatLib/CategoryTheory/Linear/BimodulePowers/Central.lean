/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:26:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Quotient


/-! # Central tensors give natural bimodule endomorphisms

Right actions commute with the entire vertex algebra. Centrality is
used separately at each of the n internal relations and at the outer
left action.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}

variable (X : Fin n → Modules k R) (z : centre k R n)

theorem act_comm (p : power k R n) (t : raw X) :
    act X p (act X z.val t) = act X z.val (act X p t) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    Subalgebra.mem_center_iff.mp z.property p]

theorem act_balanced : Balanced X ((π X).comp (act X z.val)) := by
  intro i a t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← rightAt_act, π_balanced X i, act_comm]

def actionMap : (word X).X →ₗ[k] (word X).X := (act_balanced X z).lift

theorem actionMap_π (t : raw X) :
    actionMap X z (π X t) = π X (act X z.val t) := (act_balanced X z).lift_π t

/-- The endomorphism at an arbitrary tuple. -/
def action : word X ⟶ word X := by
  refine ofLinear (actionMap X z) ?_ ?_
  · intro a w
    obtain ⟨t,rfl⟩ := π_surjective X w
    rw [← π_first, actionMap_π, actionMap_π, ← π_first, act_comm]
  · intro a w
    obtain ⟨t,rfl⟩ := π_surjective X w
    rw [← π_last, actionMap_π, actionMap_π, ← π_last, rightAt_act]

theorem action_π (t : raw X) :
    underlying (action X z) (π X t) = π X (act X z.val t) := actionMap_π X z t

variable {X}

theorem action_natural {Y : Fin n → Modules k R} (f : X ⟶ Y) :
    wordMap f ≫ action Y z = action X z ≫ wordMap f := by
  apply hom_ext
  intro w
  obtain ⟨t,rfl⟩ := π_surjective X w
  rw [underlying_comp, underlying_comp, action_π, π_natural, action_π, π_natural, act_natural]

theorem word_ext {Y : Fin n → Modules k R} {f g : word X ⟶ word Y}
    (h : ∀ t, underlying f (π X t) = underlying g (π X t)) : f = g := by
  apply hom_ext
  intro x
  obtain ⟨t,rfl⟩ := π_surjective X x
  exact h t

variable (X)

/-- Composition of these endomorphisms is multiplication in the centre. -/
def actionAlg : centre k R n →ₐ[k] End (word X) := by
  let f : centre k R n →ₗ[k] End (word X) := {
    toFun z := End.of (action X z)
    map_add' z w := by
      apply End.ext
      refine word_ext fun t => ?_
      change underlying (action X (z+w)) (π X t) =
        underlying (action X z) (π X t) + underlying (action X w) (π X t)
      rw [action_π, action_π, action_π, Subalgebra.coe_add, map_add,
        LinearMap.add_apply, map_add]
    map_smul' r z := by
      apply End.ext
      refine word_ext fun t => ?_
      change underlying (action X (r • z)) (π X t) = r • underlying (action X z) (π X t)
      rw [action_π, action_π, Subalgebra.coe_smul, map_smul, LinearMap.smul_apply, map_smul] }
  refine AlgHom.ofLinearMap f ?_ ?_
  · apply End.ext
    refine word_ext fun t => ?_
    change underlying (action X 1) (π X t) = π X t
    rw [action_π, Subalgebra.coe_one, map_one, Module.End.one_apply]
  · intro z w
    apply End.ext
    refine word_ext fun t => ?_
    change underlying (action X (z*w)) (π X t) =
      underlying (action X z) (underlying (action X w) (π X t))
    rw [action_π, action_π, action_π, Subalgebra.coe_mul, map_mul, Module.End.mul_apply]

variable (k R n)

/-- The natural endomorphisms of the right-associated tensor product. -/
abbrev Operators := End (TensorNerve.evaluated (𝟭 (Modules k R)) n)

/-- Act by a central tensor in a way natural in all variables. -/
def onWords : centre k R n →ₐ[k] Operators k R n where
  toFun z := End.of {
    app X := action X z
    naturality _ _ f := action_natural z f }
  map_zero' := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_zero (actionAlg X))))
  map_one' := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_one (actionAlg X))))
  map_mul' a b := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_mul (actionAlg X) a b)))
  map_add' a b := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_add (actionAlg X) a b)))
  commutes' r := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom ((actionAlg X).commutes r)))

variable {k R n}

theorem onWords_apply (z : centre k R n) (X : Fin n → Modules k R) (t : raw X) :
    underlying ((onWords k R n z).asHom.app X) (π X t) = π X (act X z.val t) :=
  action_π X z t

end CatLib.BimodulePowers
