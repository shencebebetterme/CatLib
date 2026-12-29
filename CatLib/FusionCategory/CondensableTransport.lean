/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:47:56 +08:00
-/
module

public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.TensorCategory.Module.RightModuleTransport

/-! # Connected étale algebras under a linear braided equivalence

Apply the monoid functor to a connected étale algebra and all its
algebra maps. On isomorphism classes this preserves and reflects the
embedding order. The rank of the category of right modules is preserved
as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEquivalence
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    (E : LinearBraidedEquivalence k C D)

/-- The restriction of the monoid functor to connected étale algebras. -/
def condensableFunctor : (condensableAlgebras k C).FullSubcategory ⥤
    (condensableAlgebras k D).FullSubcategory :=
  (condensableAlgebras k D).lift ((condensableAlgebras k C).ι ⋙ E.equiv.functor.mapMon)
    fun A => IsConnectedEtaleAlgebraObject.map E.equiv.functor E.equiv.fullyFaithfulFunctor
      (A := A.obj.X) A.property

/-- The induced order isomorphism on connected étale algebra classes. -/
def condensableClasses : CondensableAlgebraClass k C ≃o CondensableAlgebraClass k D where
  toFun := (ThinSkeleton.map E.condensableFunctor).obj
  invFun := (ThinSkeleton.map E.symm.condensableFunctor).obj
  left_inv x := by
    let := E.equiv.inverseMonoidal
    induction x using Quotient.inductionOn with
    | h A => exact Quotient.sound ⟨ObjectProperty.isoMk _ (E.equiv.mapMon.unitIso.app A.obj).symm⟩
  right_inv x := by
    let := E.equiv.inverseMonoidal
    induction x using Quotient.inductionOn with
    | h A => exact Quotient.sound ⟨ObjectProperty.isoMk _ (E.equiv.mapMon.counitIso.app A.obj)⟩
  map_rel_iff' := by
    let := E.equiv.inverseMonoidal
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | h A B =>
      constructor
      · rintro ⟨f⟩
        exact ⟨ObjectProperty.homMk (E.equiv.mapMon.functor.preimage f.hom)⟩
      · rintro ⟨f⟩
        exact ⟨E.condensableFunctor.map f⟩

@[simp] theorem condensableClasses_of {A : C} [MonObj A]
    (a : IsConnectedEtaleAlgebraObject k A) :
    E.condensableClasses (CondensableAlgebraClass.of a) =
      CondensableAlgebraClass.of (a.map E.equiv.functor E.equiv.fullyFaithfulFunctor) := rfl

/-- The induced equivalence of module categories gives a bijection of simples. -/
theorem rightModuleRank (A : C) [MonObj A] :
    Nat.card (SimpleClass (RightModules (E.equiv.functor.obj A))) =
      Nat.card (SimpleClass (RightModules A)) :=
  Nat.card_congr (SimpleClass.equivOfEquivalence
    (RightModules.mapAlgebra E.equiv.functor A).asEquivalence).symm

end CatLib.LinearBraidedEquivalence
