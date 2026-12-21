/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:51:02 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Natural

/-! # Dagger quasi-inverses and unitary unit and counit -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

open CatLib.Unitary
variable {A : Type*} [Category* A] [DaggerCategory A] (F : A ⥤ C)
  [F.IsEquivalence] (H : PreservesDagger F)
include H

/-- A dagger equivalence can be equipped with a dagger quasi-inverse,
without altering the forward functor. -/
theorem dagger_equivalence :
    ∃ (G : C ⥤ A) (u : 𝟭 A ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 C),
      PreservesDagger G ∧ (∀ X, IsUnitaryIso (u.app X)) ∧
      (∀ X, IsUnitaryIso (v.app X)) ∧
      ∀ X, F.map (u.hom.app X) ≫ v.hom.app (F.obj X) = 𝟙 _ := by
  let e (X : C) := phase (F.objObjPreimageIso X)
  have E (X : C) : IsUnitaryIso (e X) := phase_unitary _
  let G : C ⥤ A := {
    obj := F.objPreimage
    map := fun {X Y} f => F.preimage ((e X).hom ≫ f ≫ (e Y).inv)
    map_id := by intro; apply F.map_injective; simp
    map_comp := by intros; apply F.map_injective; simp }
  have m {X Y : C} (f : X ⟶ Y) :
      F.map (G.map f) = (e X).hom ≫ f ≫ (e Y).inv := F.map_preimage _
  have K : PreservesDagger G := by
    intro X Y f
    apply F.map_injective
    rw [H,m,m,DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,E X,
      show dagger (e Y).inv = _ from (E Y).symm,Category.assoc]
    rfl
  let v : G ⋙ F ≅ 𝟭 C := NatIso.ofComponents e (by
    intro X Y f
    change F.map (G.map f) ≫ _ = _
    rw [m]
    simp)
  let u : 𝟭 A ≅ F ⋙ G := NatIso.ofComponents (fun X => F.preimageIso (e (F.obj X)).symm) (by
    intro X Y f
    apply F.map_injective
    change F.map (f ≫ F.preimage _) = F.map (F.preimage _ ≫ G.map (F.map f))
    rw [Functor.map_comp,Functor.map_comp,m]
    simp)
  refine ⟨G,u,v,K,?_,E,?_⟩
  · intro X
    apply F.map_injective
    rw [H]
    change dagger (F.map (F.preimage (e (F.obj X)).inv)) =
      F.map (F.preimage (e (F.obj X)).hom)
    rw [F.map_preimage,F.map_preimage]
    exact (E _).symm
  · intro X
    change F.map (F.preimage (e (F.obj X)).inv) ≫ (e (F.obj X)).hom = _
    rw [F.map_preimage,Iso.inv_hom_id]
    rfl

end CatLib.CStarCategory
