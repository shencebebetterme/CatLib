/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:38:12 +08:00
-/
module

public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.FusionCategory.CondensableOrder

/-! # Lifting through the category of connected étale extensions

An equivalence with the category of étale algebras under a fixed base
allows every *further* algebra extension to be lifted, including its
specified inclusion. On algebra classes this gives surjectivity on
each upper interval. No identification of different base embeddings
is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {A : C} [MonObj A] [IsCommMonObj A]
    (E : (connectedEtale k D).FullSubcategory ≌
      ((connectedEtale k C).inverseImage (Under.forget (CommMon.mk A))).FullSubcategory)

/-- Regard the commutativity of a connected étale algebra as part of
its structure in the category of commutative algebras. -/
def toConnectedEtale : (condensableAlgebras k D).FullSubcategory ⥤
    (connectedEtale k D).FullSubcategory where
  obj B := by
    letI := B.property.1.1
    exact ⟨CommMon.mk B.obj.X, B.property⟩
  map f := by
    refine ObjectProperty.homMk ?_
    exact CommMon.homMk f.hom

/-- Forget the base embedding of an algebra represented by the equivalence. -/
def extensionFunctor : (condensableAlgebras k D).FullSubcategory ⥤
    (condensableAlgebras k C).FullSubcategory :=
  (condensableAlgebras k C).lift (toConnectedEtale ⋙ E.functor ⋙
    (ObjectProperty.ι _) ⋙ Under.forget (CommMon.mk A) ⋙ CommMon.forget₂Mon C)
    (fun B => (E.functor.obj (toConnectedEtale.obj B)).property)

/-- The corresponding map on algebra classes. Distinct embeddings of the
same algebra may have the same image. -/
def extensionClasses : CondensableAlgebraClass k D →o CondensableAlgebraClass k C where
  toFun := (ThinSkeleton.map (extensionFunctor E)).obj
  monotone' := (ThinSkeleton.map (extensionFunctor E)).monotone

/-- Lift an algebra homomorphism, specifying its codomain up to an algebra
isomorphism commuting with the given homomorphism. -/
theorem lift_under_extension (b : (connectedEtale k D).FullSubcategory)
    (y : (connectedEtale k C).FullSubcategory)
    (g : (E.functor.obj b).obj.right.toMon ⟶ y.obj.toMon) :
    ∃ (z : (connectedEtale k D).FullSubcategory) (f : b ⟶ z)
      (i : (E.functor.obj z).obj.right.toMon ≅ y.obj.toMon),
      (E.functor.map f).hom.right.hom ≫ i.hom = g := by
  let q := (connectedEtale k C).inverseImage (Under.forget (CommMon.mk A))
  let p : (E.functor.obj b).obj.right ⟶ y.obj := CommMon.homMk g
  let Y : q.FullSubcategory := ⟨Under.mk ((E.functor.obj b).obj.hom ≫ p), y.property⟩
  let v : E.functor.obj b ⟶ Y := ObjectProperty.homMk (Under.homMk p rfl)
  let z := E.inverse.obj Y
  let t := E.counitIso.app Y
  let u : b ⟶ z := E.functor.preimage (v ≫ t.inv)
  let U := q.ι ⋙ Under.forget (CommMon.mk A) ⋙ CommMon.forget₂Mon C
  refine ⟨z, u, U.mapIso t, ?_⟩
  change U.map (E.functor.map u) ≫ U.map t.hom = U.map v
  rw [← U.map_comp]
  exact U.congr_map (by rw [show E.functor.map u = v ≫ t.inv from E.functor.map_preimage _,
    Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Every extension of an image lifts to an extension of the specified
source. This is stronger than merely describing the range. -/
theorem extensionClasses_image_Ici (x : CondensableAlgebraClass k D) :
    extensionClasses E '' Set.Ici x = Set.Ici (extensionClasses E x) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨z, h, rfl⟩
    exact (extensionClasses E).monotone h
  refine Quotient.inductionOn₂ x y ?_
  rintro B Y ⟨g⟩
  obtain ⟨z,f,i,_⟩ := lift_under_extension E (toConnectedEtale.obj B)
    (toConnectedEtale.obj Y) g.hom
  exact ⟨of (A := z.obj.X) z.property, ⟨ObjectProperty.homMk f.hom.hom⟩,
    Quotient.sound ⟨ObjectProperty.isoMk _ i⟩⟩

/-- Each underlying algebra contains the base algebra. -/
theorem base_le_extensionClasses (ha : IsConnectedEtaleAlgebraObject k A)
    (x : CondensableAlgebraClass k D) : of ha ≤ extensionClasses E x := by
  refine Quotient.inductionOn x ?_
  intro B
  exact ⟨ObjectProperty.homMk (E.functor.obj (toConnectedEtale.obj B)).obj.hom.hom⟩

end CatLib.CondensableAlgebraClass
