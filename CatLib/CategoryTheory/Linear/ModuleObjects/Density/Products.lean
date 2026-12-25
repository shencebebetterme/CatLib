/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:21:50 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Whiskering


/-! # Restriction on natural transformations of several variables
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E]

open scoped CategoryTheory.Prod

theorem pre_prod_right (S : B ⥤ D) {F G : C × D ⥤ E}
    (h : ∀ X Y : C, Function.Bijective (pre S (Prod.sectR X D ⋙ F) (Prod.sectR Y D ⋙ G))) :
    Function.Bijective (pre ((𝟭 C).prod S) F G) := by
  let P := (whiskeringLeft B D E).obj S
  let T := (𝟭 C).prod S
  have b := post_bijective P (curry.obj F) (curry.obj G) h
  let e := (curryObjProdComp (𝟭 C) S F).homCongr (curryObjProdComp (𝟭 C) S G)
  apply ((e.bijective.comp (fullyFaithfulCurry.map_bijective (T ⋙ F) (T ⋙ G))).of_comp_iff'
    (pre T F G)).mp
  have eq : (e ∘ curry.map) ∘ pre T F G =
      (fun t => whiskerRight t P) ∘ (curry.map : (F ⟶ G) → _) := by
    funext t
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext Y
    change 𝟙 _ ≫ t.app (X, S.obj Y) ≫ 𝟙 _ = t.app (X, S.obj Y)
    rw [id_comp, comp_id]
  rw [eq]
  exact b.comp (fullyFaithfulCurry.map_bijective _ _)

theorem pre_prod_left (R : A ⥤ C) {F G : C × D ⥤ E}
    (h : ∀ X Y : D, Function.Bijective (pre R (Prod.sectL C X ⋙ F) (Prod.sectL C Y ⋙ G))) :
    Function.Bijective (pre (R.prod (𝟭 D)) F G) := by
  have b : Function.Bijective (pre ((𝟭 D).prod R) (CategoryTheory.Prod.swap D C ⋙ F) (CategoryTheory.Prod.swap D C ⋙ G)) :=
    pre_prod_right R h
  exact ((pre_equivalence (CategoryTheory.Prod.swap D A) _ _).of_comp_iff' _).mp
    (b.comp (pre_equivalence (CategoryTheory.Prod.swap D C) F G))

/-- It is enough to check the restriction of each variable separately, with
independent fixed objects for the source and target. -/
theorem pre_prod (R : A ⥤ C) (S : B ⥤ D) {F G : C × D ⥤ E}
    (h : ∀ X Y : D, Function.Bijective (pre R (Prod.sectL C X ⋙ F) (Prod.sectL C Y ⋙ G)))
    (i : ∀ X Y : C, Function.Bijective (pre S (Prod.sectR X D ⋙ F) (Prod.sectR Y D ⋙ G))) :
    Function.Bijective (pre (R.prod S) F G) := by
  have p := pre_prod_right S i
  have q : Function.Bijective (pre (R.prod (𝟭 B)) ((𝟭 C).prod S ⋙ F) ((𝟭 C).prod S ⋙ G)) := by
    apply pre_prod_left
    intro X Y
    exact pre_iso_target (F := Prod.sectL C (S.obj X) ⋙ F) (G := Prod.sectL C (S.obj Y) ⋙ G)
      (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro a b f
      change F.map (f ×ₘ 𝟙 (S.obj X)) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (f ×ₘ S.map (𝟙 X))
      rw [S.map_id, id_comp, comp_id])) (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro a b f
      change G.map (f ×ₘ 𝟙 (S.obj Y)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (f ×ₘ S.map (𝟙 Y))
      rw [S.map_id, id_comp, comp_id])) (h (S.obj X) (S.obj Y))
  exact q.comp p

end CatLib.ModuleObjects.Density
