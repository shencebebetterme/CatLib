/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:04:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Reflexive presentations and their images under functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe r
variable {C D : Type*} [Category.{r} C] [Category.{r} D] {X Y Z : C}

/-- A reflexive coequalizer with specified projection. -/
structure ReflexiveQuotient (f g : X ⟶ Y) (p : Y ⟶ Z) : Prop where
  pair : IsReflexivePair f g
  condition : f ≫ p = g ≫ p
  colimit : Nonempty (IsColimit (Cofork.ofπ p condition))

namespace ReflexiveQuotient
variable {f g : X ⟶ Y} {p : Y ⟶ Z} (h : ReflexiveQuotient f g p)

theorem chosen (f g : X ⟶ Y) [IsReflexivePair f g] [HasCoequalizer f g] :
    ReflexiveQuotient f g (coequalizer.π f g) :=
  ⟨inferInstance,coequalizer.condition _ _,⟨coequalizerIsCoequalizer f g⟩⟩

include h

theorem epi : Epi p :=
  ⟨fun _ _ e => Cofork.IsColimit.hom_ext h.colimit.some e⟩

def desc {W : C} (u : Y ⟶ W) (eq : f ≫ u = g ≫ u) : Z ⟶ W :=
  (Cofork.IsColimit.desc' h.colimit.some u eq).1

@[reassoc] theorem fac {W : C} (u : Y ⟶ W) (eq : f ≫ u = g ≫ u) :
    p ≫ h.desc u eq = u :=
  (Cofork.IsColimit.desc' h.colimit.some u eq).2

theorem map (F : C ⥤ D) [Monad.PreservesColimitOfIsReflexivePair F] :
    ReflexiveQuotient (F.map f) (F.map g) (F.map p) := by
  let := h.pair
  obtain ⟨s,sf,sg⟩ := IsReflexivePair.common_section f g
  exact ⟨IsReflexivePair.mk' (F.map s) (by rw [← F.map_comp,sf,F.map_id])
    (by rw [← F.map_comp,sg,F.map_id]),by rw [← F.map_comp,← F.map_comp,h.condition],
    ⟨isColimitCoforkMapOfIsColimit F h.condition h.colimit.some⟩⟩

theorem iso {X' Y' Z' : C} {f' g' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
    (h' : ReflexiveQuotient f' g' p') (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    [IsIso a] [IsIso b] (u : a ≫ f' = f ≫ b) (v : a ≫ g' = g ≫ b)
    (w : p ≫ c = b ≫ p') : IsIso c := by
  let := h.epi
  let := h'.epi
  have e : f' ≫ inv b ≫ p = g' ≫ inv b ≫ p := by
    apply (cancel_epi a).mp
    rw [← Category.assoc,u,← Category.assoc a,v,Category.assoc,Category.assoc g,
      IsIso.hom_inv_id_assoc,h.condition]
  refine ⟨h'.desc _ e, (cancel_epi p).mp ?_, (cancel_epi p').mp ?_⟩
  · rw [← Category.assoc,w,Category.assoc,h'.fac,IsIso.hom_inv_id_assoc,Category.comp_id]
  · rw [← Category.assoc,h'.fac,Category.assoc,w,IsIso.inv_hom_id_assoc,Category.comp_id]

omit h in
theorem split (s : Z ⟶ Y) (t : Y ⟶ X) (eq : f ≫ p = g ≫ p)
    (sp : s ≫ p = 𝟙 _) (tf : t ≫ f = 𝟙 _) (tg : t ≫ g = p ≫ s)
    [IsReflexivePair f g] : ReflexiveQuotient f g p := by
  refine ⟨inferInstance,eq,⟨Cofork.IsColimit.mk' _ fun c => ⟨s ≫ c.π,?_,?_⟩⟩⟩
  · change p ≫ s ≫ _ = _
    rw [← Category.assoc,← tg,Category.assoc,← c.condition,← Category.assoc,tf,Category.id_comp]
  · intro m e
    change p ≫ m = c.π at e
    erw [← e,← Category.assoc,sp,Category.id_comp]

end ReflexiveQuotient
end CatLib
