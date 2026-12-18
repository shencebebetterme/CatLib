/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:18:29 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Universal

/-! # Strong monoidal functors on pivotal covers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

variable (F : C ⥤ D) [F.Monoidal]

/-- Apply a tensor functor to a pivotal object, then use its double-dual comparison. -/
def map : PivotalPair C ⥤ PivotalPair D where
  obj := image F
  map f := ⟨F.map f.1, image_natural F f⟩
  map_id X := Subtype.ext (F.map_id X.obj)
  map_comp f g := Subtype.ext (F.map_comp f.1 g.1)

instance : (map F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := isoMk (εIso F) (image_unit F)
  μIso := fun X Y => isoMk (μIso F X.obj Y.obj) (image_tensor F X Y)
  μIso_hom_natural_left := fun f Y => Subtype.ext (μ_natural_left F f.1 Y.obj)
  μIso_hom_natural_right := fun X f => Subtype.ext (μ_natural_right F X.obj f.1)
  associativity := fun X Y Z =>
    Subtype.ext (Functor.LaxMonoidal.associativity F X.obj Y.obj Z.obj)
  left_unitality := fun X => Subtype.ext (Functor.LaxMonoidal.left_unitality F X.obj)
  right_unitality := fun X => Subtype.ext (Functor.LaxMonoidal.right_unitality F X.obj) }

theorem map_preserves : Preserves (map F) (pivotal C) (pivotal D) :=
  fun _ => Subtype.ext rfl

instance [F.Faithful] : (map F).Faithful where
  map_injective h := Subtype.ext (F.map_injective (congrArg Subtype.val h))

instance [F.Full] [F.Faithful] : (map F).Full where
  map_surjective {X Y} f := by
    let g := F.preimage (X := X.obj) (Y := Y.obj) f.1
    have e : F.map g = f.1 := F.map_preimage _
    have h := reflect_natural F (Pairings.ofLift X.lift) (Pairings.ofLift Y.lift) g (by
      rw [push_ofLift, push_ofLift,e]
      exact f.2)
    rw [Pairings.liftIso_ofLift, Pairings.liftIso_ofLift] at h
    exact ⟨⟨g,h⟩, Subtype.ext e⟩

instance [F.IsEquivalence] : (map F).EssSurj where
  mem_essImage Y := by
    let X := F.objPreimage Y.obj
    let i : F.obj X ≅ Y.obj := F.objObjPreimageIso _
    let e := (i ≪≫ Y.lift ≪≫ (doubleDual D).mapIso i.symm) ≪≫ (doubleComparison F X).symm
    refine ⟨⟨X, F.preimageIso e⟩, ⟨isoMk i ?_⟩⟩
    change _ = (F.map (F.preimageIso e).hom ≫ (doubleComparison F X).hom) ≫
      (doubleDual D).map i.hom
    rw [CategoryTheory.Functor.preimageIso_hom,F.map_preimage]
    simp [e, ← (doubleDual D).map_comp]

/-- Corollary 4.7. Equivalences lift without choices of ambient pivots. -/
instance map_equivalence [F.IsEquivalence] : (map F).IsEquivalence where


end CatLib.FusionCenter.PivotalPair
