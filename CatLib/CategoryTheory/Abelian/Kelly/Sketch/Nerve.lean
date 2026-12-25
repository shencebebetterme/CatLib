/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:25:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Reflection


/-! # The restricted Hom functor associated with a model

For a functor H respecting the relations, the presheaf Hom(H(−),Z)
is local for each Z. The Yoneda bijection for reflected representables
then identifies maps from each generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable (H : X ⥤ E) [H.Additive] [H.Linear k]

/-- The presheaf of maps from H to a fixed object. -/
def restricted : E ⥤ Psh k X :=
  (additiveLinear k X).lift
    (linearYoneda k E ⋙ (Functor.whiskeringLeft _ _ _).obj H.op) (fun Z => by
      have : H.op.Linear k := ⟨fun f a => congrArg Quiver.Hom.op (H.map_smul a f.unop)⟩
      exact ⟨inferInstanceAs (H.op ⋙ (linearYoneda k E).obj Z).Additive,
        inferInstanceAs ((H.op ⋙ (linearYoneda k E).obj Z).Linear k)⟩)

variable {I : Type u} {r : I → Relation X} (h : Respects r H)

def sectionEquiv (A : X) (Z : E) :
    ((y k X).obj A ⟶ (restricted k H).obj Z) ≃ₗ[k] (H.obj A ⟶ Z) :=
  evaluate A _

theorem section_left {A B : X} (f : A ⟶ B) {Z : E} (g : (y k X).obj B ⟶ (restricted k H).obj Z) :
    sectionEquiv k H A Z ((y k X).map f ≫ g) = H.map f ≫ sectionEquiv k H B Z g :=
  evaluate_left _ _ _ _

include h in
theorem restricted_local (Z : E) : models k r ((restricted k H).obj Z) := by
  rw [models_iff]
  intro i a ha
  have e : H.map (r i).f ≫ sectionEquiv k H _ Z a = 0 := by
    rw [← section_left,ha,map_zero]
  obtain ⟨b,hb,u⟩ := h i Z _ e
  refine ⟨(sectionEquiv k H _ Z).symm b,?_,fun c hc => ?_⟩
  · apply (sectionEquiv k H _ Z).injective
    rw [section_left,LinearEquiv.apply_symm_apply,hb]
  · apply (sectionEquiv k H _ Z).injective
    rw [LinearEquiv.apply_symm_apply]
    apply u
    rw [← section_left,hc]

/-- The domain of the partial left adjoint will contain the finite
colimit closure of the free models. -/
def nerve (h : Respects r H) : E ⥤ Models k r :=
  (models k r).lift (restricted k H) (restricted_local k H h)

instance : (nerve k H h).Additive where
  map_add {A B} {f g} := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun Z => ModuleCat.hom_ext (LinearMap.ext fun t => ?_))
    exact Preadditive.comp_add _ _ _ t f g

instance : (nerve k H h).Linear k where
  map_smul {A B} f a := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun Z => ModuleCat.hom_ext (LinearMap.ext fun t => ?_))
    exact Linear.comp_smul _ _ _ t a f

def freeEquiv (A : X) (Z : E) :
    ((free k r).obj A ⟶ (nerve k H h).obj Z) ≃ₗ[k] (H.obj A ⟶ Z) :=
  point k r A _

theorem freeEquiv_left {A B : X} (f : A ⟶ B) {Z : E}
    (a : (free k r).obj B ⟶ (nerve k H h).obj Z) :
    freeEquiv k H h A Z ((free k r).map f ≫ a) = H.map f ≫ freeEquiv k H h B Z a :=
  point_left k r f _ a

theorem freeEquiv_right {A : X} {Z W : E}
    (a : (free k r).obj A ⟶ (nerve k H h).obj Z) (f : Z ⟶ W) :
    freeEquiv k H h A W (a ≫ (nerve k H h).map f) = freeEquiv k H h A Z a ≫ f :=
  point_right k r _ a

end CatLib.Kelly.Sketch
