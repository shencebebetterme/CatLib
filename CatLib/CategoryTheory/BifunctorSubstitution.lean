/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:42:19 +08:00
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Substitution in a bifunctor with fully faithful partial evaluation -/

@[expose] public section
noncomputable section
namespace CatLib.BifunctorSubstitution
open CategoryTheory Functor
open scoped CategoryTheory.Prod
set_option maxHeartbeats 500000
variable {C B M V : Type*} [Category* C] [Category* B] [Category* M] [Category* V]
set_option backward.isDefEq.respectTransparency false

/-- Curry with the second variable as the parameter. -/
def curried : C × B ⥤ V ≌ B ⥤ C ⥤ V :=
  currying.symm.trans flipping

variable (S : C × B ⥤ V)

abbrev family := curried.functor.obj S

variable (M) in
/-- Substitute an M-indexed family of objects into the second slot of S. -/
def substitute : (M ⥤ B) ⥤ C × M ⥤ V :=
  Prod.sectR (𝟭 C) (M ⥤ B) ⋙ prodFunctor ⋙ (whiskeringRight _ _ _).obj S

def comparison (F : M ⥤ B) :
    F ⋙ family S ≅ family ((substitute M S).obj F) :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro c d f
    change S.map (f ×ₘ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ S.map (f ×ₘ F.map (𝟙 m))
    rw [F.map_id,Category.comp_id,Category.id_comp])) (by
      intro m n f
      ext c
      change S.map (𝟙 c ×ₘ F.map f) ≫ 𝟙 _ = 𝟙 _ ≫ S.map (𝟙 c ×ₘ F.map f)
      rw [Category.comp_id,Category.id_comp])

variable [ (family S).Faithful ]

instance substitute_faithful : (substitute M S).Faithful where
  map_injective {F G} α β h := by
    ext m
    apply (family S).map_injective
    ext c
    exact NatTrans.congr_app h (c,m)

variable [ (family S).Full ]

instance substitute_full : (substitute M S).Full where
  map_surjective {F G} α := by
    let β := (comparison S F).hom ≫ curried.functor.map α ≫ (comparison S G).inv
    obtain ⟨γ,h⟩ := ((whiskeringRight M _ _).obj (family S)).map_surjective
      (X := F) (Y := G) β
    refine ⟨γ,?_⟩
    ext ⟨c,m⟩
    have eq := NatTrans.congr_app (NatTrans.congr_app h m) c
    change S.map (𝟙 c ×ₘ γ.app m) = 𝟙 _ ≫ α.app (c,m) ≫ 𝟙 _ at eq
    rw [Category.id_comp,Category.comp_id] at eq
    exact eq

omit [(family S).Faithful] [(family S).Full] in
/-- Uncurry an identification of families. -/
def isoOfFamily {F : M ⥤ B} {T : C × M ⥤ V}
    (e : F ⋙ family S ≅ family T) : (substitute M S).obj F ≅ T :=
  curried.functor.preimageIso ((comparison S F).symm ≪≫ e)
end CatLib.BifunctorSubstitution
