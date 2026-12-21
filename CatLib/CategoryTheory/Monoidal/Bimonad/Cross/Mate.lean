/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:09:03 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Yoneda

/-! # The mate of a triangle of right adjoints -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {D E : Type*} [Category.{v} D] [Category.{v} E]
    {F : C ⥤ D} {U : D ⥤ C} {G : C ⥤ E} {V : E ⥤ C}
    (a : F ⊣ U) (b : G ⊣ V) (K : D ⥤ E) (i : U ≅ K ⋙ V)

def mate (X : C) : G.obj X ⟶ K.obj (F.obj X) :=
  (b.homEquiv _ _).symm (a.unit.app X ≫ i.hom.app (F.obj X))

@[reassoc] theorem mate_unit (X : C) :
    b.unit.app X ≫ V.map (mate a b K i X) = a.unit.app X ≫ i.hom.app (F.obj X) :=
  (b.homEquiv _ _).apply_symm_apply _

@[reassoc] theorem mate_natural {X Y : C} (f : X ⟶ Y) :
    G.map f ≫ mate a b K i Y = mate a b K i X ≫ K.map (F.map f) := by
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_left,b.homEquiv_naturality_right,mate,mate,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,← a.unit_naturality_assoc,assoc]
  exact congrArg (a.unit.app X ≫ ·) (i.hom.naturality (F.map f))

@[reassoc] theorem mate_counit (M : D) :
    mate a b K i (U.obj M) ≫ K.map (a.counit.app M) =
      G.map (i.hom.app M) ≫ b.counit.app (K.obj M) := by
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_left,b.homEquiv_naturality_right,mate,Equiv.apply_symm_apply,
    assoc]
  erw [← i.hom.naturality,← assoc,a.right_triangle_components,id_comp,
    CategoryTheory.Adjunction.homEquiv_unit,b.right_triangle_components,comp_id]
  rfl

theorem mate_bijective [K.Full] [K.Faithful] (X : C) (M : D) :
    Function.Bijective (fun g : K.obj (F.obj X) ⟶ K.obj M => mate a b K i X ≫ g) := by
  let j : (K.obj (F.obj X) ⟶ K.obj M) ≃ (G.obj X ⟶ K.obj M) :=
    (Functor.FullyFaithful.ofFullyFaithful K).homEquiv.symm.trans ((a.homEquiv X M).trans
      (((i.app M).homToEquiv).trans (b.homEquiv _ _).symm))
  suffices (fun g => mate a b K i X ≫ g) = j from this.symm ▸ j.bijective
  funext g
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_right,mate,Equiv.apply_symm_apply,assoc]
  change _ = b.homEquiv _ _ ((b.homEquiv _ _).symm
    (a.homEquiv X M (K.preimage g) ≫ i.hom.app M))
  rw [Equiv.apply_symm_apply,CategoryTheory.Adjunction.homEquiv_unit,assoc,
    i.hom.naturality,Functor.comp_map,K.map_preimage]

instance mate_iso [K.IsEquivalence] (X : C) : IsIso (mate a b K i X) := by
  apply isIso_of_coyoneda_map_bijective
  intro Y
  let j := K.objObjPreimageIso Y
  let w := mate a b K i X
  change Function.Bijective (fun g : _ ⟶ Y => w ≫ g)
  constructor
  · intro f g t
    rw [← cancel_mono j.inv]
    apply (mate_bijective a b K i X (K.objPreimage Y)).1
    exact (assoc w f j.inv).symm.trans ((congrArg (· ≫ j.inv) t).trans (assoc w g j.inv))
  · intro f
    obtain ⟨g,hg⟩ := (mate_bijective a b K i X (K.objPreimage Y)).2 (f ≫ j.inv)
    change w ≫ g = _ at hg
    exact ⟨g ≫ j.hom,by change w ≫ g ≫ j.hom = f; rw [← assoc,hg,assoc,j.inv_hom_id,comp_id]⟩

end CatLib.Bimonad.Cross
