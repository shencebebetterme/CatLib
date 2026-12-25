/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:35:56 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Underlying

/-! # The centralizer on the underlying functor
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- Transformations preserving the action on the output. -/
abbrev equivariant := Subalgebra.centralizer k (Set.range (actionMap k K F))

theorem mem_equivariant (s : End (underlying k K F)) :
    s ∈ equivariant k K F ↔ ∀ a, Commute (actionMap k K F a) s := by
  rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h a => h _ ⟨a,rfl⟩, by rintro h _ ⟨a,rfl⟩; exact h a⟩

theorem restrict_equivariant (s : End (lift k K F)) :
    restrict k K F s ∈ equivariant k K F :=
  (mem_equivariant _ _ _ _).mpr fun a =>
    End.ext (NatTrans.ext (funext fun X => (comm (s.asHom.app X) a).symm))

/-- Restore the equivariance condition without altering any components. -/
def restore (s : equivariant k K F) : End (lift k K F) := .of {
  app X := ⟨s.val.asHom.app X, fun a => NatTrans.congr_app (congrArg End.asHom
    ((mem_equivariant k K F _).mp s.property a).eq.symm) X⟩
  naturality _ _ f := ext (s.val.asHom.naturality f) }

theorem restrict_restore (s : equivariant k K F) : restrict k K F (restore k K F s) = s.val := rfl

/-- The algebra of transformations on the category of module objects is a centralizer. -/
def equivariantEquiv : End (lift k K F) ≃ₐ[k] equivariant k K F where
  __ := (restrict k K F).codRestrict (equivariant k K F) (restrict_equivariant k K F)
  invFun := restore k K F
  left_inv _ := rfl
  right_inv _ := rfl

end CatLib.ModuleObjects
