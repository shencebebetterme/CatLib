/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:47:56 +08:00
-/
module

public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.TensorCategory.Module.RightModuleTransport

/-! # Connected étale algebras under fully faithful linear braided functors

Apply the monoid functor to a connected étale algebra and all its
algebra maps. On isomorphism classes this preserves and reflects the
embedding order. The rank of the category of right modules is preserved
as well.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]

namespace CondensableAlgebraClass

variable (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)

/-- Restrict the monoid functor of a fully faithful braided functor to
connected étale algebras. -/
def mapFunctor : (condensableAlgebras k C).FullSubcategory ⥤
    (condensableAlgebras k D).FullSubcategory :=
  (condensableAlgebras k D).lift ((condensableAlgebras k C).ι ⋙ F.mapMon)
    fun A => IsConnectedEtaleAlgebraObject.map F ff (A := A.obj.X) A.property

/-- A fully faithful braided functor induces an order embedding on
isomorphism classes of connected étale algebras. -/
def mapEmbedding : CondensableAlgebraClass k C ↪o CondensableAlgebraClass k D where
  toFun := (ThinSkeleton.map (mapFunctor F ff)).obj
  inj' := by
    let := ff.full
    let := ff.faithful
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | h A B =>
      intro h
      obtain ⟨e⟩ := Quotient.exact h
      exact Quotient.sound ⟨ObjectProperty.isoMk _ (F.mapMon.preimageIso
        ((condensableAlgebras k D).ι.mapIso e))⟩
  map_rel_iff' := by
    let := ff.full
    let := ff.faithful
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | h A B =>
      constructor
      · rintro ⟨f⟩
        exact ⟨ObjectProperty.homMk (F.mapMon.preimage f.hom)⟩
      · rintro ⟨f⟩
        exact ⟨(mapFunctor F ff).map f⟩

@[simp] theorem mapEmbedding_of {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    mapEmbedding F ff (of a) = of (a.map F ff) := rfl

@[simp] theorem fpDim_mapEmbedding [IsAlgClosed k] (x : CondensableAlgebraClass k C) :
    fpDim (mapEmbedding F ff x) = fpDim x := by
  induction x using Quotient.inductionOn with
  | h A =>
    exact fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm A.obj.X

end CondensableAlgebraClass

namespace LinearBraidedEquivalence

variable (E : LinearBraidedEquivalence k C D)

/-- The restriction of a braided equivalence to connected étale algebras. -/
abbrev condensableFunctor : (condensableAlgebras k C).FullSubcategory ⥤
    (condensableAlgebras k D).FullSubcategory :=
  CondensableAlgebraClass.mapFunctor E.equiv.functor E.equiv.fullyFaithfulFunctor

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
  map_rel_iff' := (CondensableAlgebraClass.mapEmbedding E.equiv.functor
    E.equiv.fullyFaithfulFunctor).map_rel_iff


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

end LinearBraidedEquivalence
end CatLib
