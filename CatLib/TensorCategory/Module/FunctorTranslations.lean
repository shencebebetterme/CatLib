/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:23:06 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.TensorCategory.Module.BimoduleReverse

/-! # Translation actions on full subcategories of module functors

Translations on the source act by precomposition and translations on
the target by postcomposition. If a property of module functors is
stable under these operations, its full subcategory is a bimodule
category. This works for any property, without linearity or exactness
hypotheses. In particular the left and right exact functor categories
share their action and coherence diagrams.

The two functor duals are described in Douglas–Schommer-Pries–Snyder,
*Dualizable tensor categories*, §2.4 and §3.2.1.
-/

@[expose] public section

noncomputable section

namespace CatLib.ModuleFunctor
open CategoryTheory Category MonoidalCategory
open MonoidalLeftAction MonoidalRightAction Functor.Monoidal
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

variable {C D E M N : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalCategory E] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- Replace the underlying natural isomorphism, preserving its module structure.
This removes the identity components of the associator and both unitors. -/
def isoWithMaps {F G : ModuleFunctor C N M} (e : F ≅ G)
    (f : F.toFunctor ⟶ G.toFunctor) (g : G.toFunctor ⟶ F.toFunctor)
    (hf : f = e.hom.hom) (hg : g = e.inv.hom) : F ≅ G where
  hom := ⟨f, by rw [hf]; exact e.hom.comm⟩
  inv := ⟨g, by rw [hg]; exact e.inv.comm⟩
  hom_inv_id := Hom.ext (by
    change f ≫ g = 𝟙 _
    rw [hf, hg]
    exact congrArg Hom.hom e.hom_inv_id)
  inv_hom_id := Hom.ext (by
    change g ≫ f = 𝟙 _
    rw [hf, hg]
    exact congrArg Hom.hom e.inv_hom_id)

/-- Maps in any full subcategory of module functors agree componentwise. -/
theorem subcategory_hom_ext {Q : ObjectProperty (ModuleFunctor C N M)}
    {F G : Q.FullSubcategory} {f g : F ⟶ G}
    (h : ∀ n, f.hom.hom.app n = g.hom.hom.app n) : f = g :=
  ObjectProperty.hom_ext Q (Hom.ext (NatTrans.ext (funext h)))

/-- Lift an isomorphism of underlying functors to the full subcategory.
Only compatibility of the forward transformation needs checking. -/
def subcategoryIso {Q : ObjectProperty (ModuleFunctor C N M)}
    {F G : Q.FullSubcategory} (e : F.obj.toFunctor ≅ G.obj.toFunctor)
    (h : IsModuleNatTrans C e.hom) : F ≅ G :=
  ObjectProperty.isoMk Q (isoMk e h (IsModuleNatTrans.inv e h))

variable (P : ObjectProperty (ModuleFunctor C N M))
variable [MonoidalRightAction D M] [t : BimoduleCategory C D M]
    [MonoidalRightAction E N] [s : BimoduleCategory C E N]

local notation "T" => t.rightTranslations
local notation "S" => s.rightTranslations

section Post

/-- The target action descends to any property stable under postcomposition
with its translations. -/
@[instance_reducible] def postAction
    (h : ∀ F : P.FullSubcategory, ∀ d, P (F.obj.comp ((T).obj d))) : MonoidalRightAction D P.FullSubcategory where
  actionObj F d := ⟨F.obj.comp ((T).obj d), h F d⟩
  actionHomLeft η d := ObjectProperty.homMk (whiskerRight η.hom ((T).obj d))
  actionHomRight F _ _ g := ObjectProperty.homMk (whiskerLeft F.obj ((T).map g))
  actionAssocIso F d d' := ObjectProperty.isoMk _ (isoWithMaps
    (((precompose F.obj M).mapIso (μIso (T) d d').symm) ≪≫
      (compAssoc F.obj ((T).obj d) ((T).obj d')).symm)
    (Functor.whiskerLeft F.obj.toFunctor (μIso (T) d d').inv.hom)
    (Functor.whiskerLeft F.obj.toFunctor (μIso (T) d d').hom.hom)
    (by ext n; exact (Category.comp_id (obj := M) _).symm)
    (by ext n; exact (Category.id_comp (obj := M) _).symm))
  actionUnitIso F := ObjectProperty.isoMk _ (isoWithMaps
    (((precompose F.obj M).mapIso (εIso (T)).symm) ≪≫ compId F.obj)
    (Functor.whiskerLeft F.obj.toFunctor (εIso (T)).inv.hom)
    (Functor.whiskerLeft F.obj.toFunctor (εIso (T)).hom.hom)
    (by ext n; exact (Category.comp_id (obj := M) _).symm)
    (by ext n; exact (Category.id_comp (obj := M) _).symm))
  actionHom_def _ _ := rfl
  actionHomRight_id c F := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.actionHomRight_id c (F.obj.toFunctor.obj n)
  id_actionHomLeft c F := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.id_actionHomLeft c (F.obj.toFunctor.obj n)
  actionHom_comp f₁ f₂ g₁ g₂ := by
    apply subcategory_hom_ext
    intro n
    have h := MonoidalRightAction.actionHom_comp (f₁.hom.hom.app n) (f₂.hom.hom.app n) g₁ g₂
    simp only [MonoidalRightAction.actionHom_def] at h
    exact h
  actionAssocIso_hom_naturality f g h := by
    apply subcategory_hom_ext
    intro n
    have h' := MonoidalRightAction.actionAssocIso_hom_naturality (f.hom.hom.app n) g h
    simp only [MonoidalRightAction.actionHom_def] at h'
    exact h'
  actionUnitIso_hom_naturality f := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.actionUnitIso_hom_naturality (f.hom.hom.app n)
  actionHomRight_whiskerRight f c F := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.actionHomRight_whiskerRight f c (F.obj.toFunctor.obj n)
  whiskerRight_actionHomLeft c _ _ f F := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.whiskerRight_actionHomLeft c f (F.obj.toFunctor.obj n)
  actionHom_associator c₁ c₂ c₃ F := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.actionHom_associator c₁ c₂ c₃ (F.obj.toFunctor.obj n)
  actionHom_leftUnitor c F := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.actionHom_leftUnitor c (F.obj.toFunctor.obj n)
  actionHom_rightUnitor c F := by
    apply subcategory_hom_ext
    intro n
    exact MonoidalRightAction.actionHom_rightUnitor c (F.obj.toFunctor.obj n)

end Post

section Pre

/-- The source action descends to any property stable under precomposition
with its translations. -/
@[instance_reducible] def preAction
    (h : ∀ e, ∀ F : P.FullSubcategory, P (((S).obj e).comp F.obj)) : MonoidalLeftAction E P.FullSubcategory where
  actionObj e F := ⟨((S).obj e).comp F.obj, h e F⟩
  actionHomLeft g F := ObjectProperty.homMk (whiskerRight ((S).map g) F.obj)
  actionHomRight e _ _ η := ObjectProperty.homMk (whiskerLeft ((S).obj e) η.hom)
  actionAssocIso e e' F := ObjectProperty.isoMk _ (isoWithMaps
    (((postcompose F.obj N).mapIso (μIso (S) e e').symm) ≪≫
      compAssoc ((S).obj e) ((S).obj e') F.obj)
    (Functor.whiskerRight (μIso (S) e e').inv.hom F.obj.toFunctor)
    (Functor.whiskerRight (μIso (S) e e').hom.hom F.obj.toFunctor)
    (by ext n; exact (Category.comp_id (obj := M) _).symm)
    (by ext n; exact (Category.id_comp (obj := M) _).symm))
  actionUnitIso F := ObjectProperty.isoMk _ (isoWithMaps
    (((postcompose F.obj N).mapIso (εIso (S)).symm) ≪≫ idComp F.obj)
    (Functor.whiskerRight (εIso (S)).inv.hom F.obj.toFunctor)
    (Functor.whiskerRight (εIso (S)).hom.hom F.obj.toFunctor)
    (by ext n; exact (Category.comp_id (obj := M) _).symm)
    (by ext n; exact (Category.id_comp (obj := M) _).symm))
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := by
    apply subcategory_hom_ext
    intro n
    rfl
  id_actionHomLeft e F := by
    apply subcategory_hom_ext
    intro n
    exact (congrArg F.obj.toFunctor.map (MonoidalRightAction.actionHomRight_id e n)).trans
      (F.obj.toFunctor.map_id _)
  actionHom_comp {c c' c''} {F F' F''} f₁ f₂ g₁ g₂ := by
    apply subcategory_hom_ext
    intro n
    show F.obj.toFunctor.map (n ⊴ᵣ (f₁ ≫ f₂)) ≫ g₁.hom.hom.app (n ⊙ᵣ c'') ≫
        g₂.hom.hom.app (n ⊙ᵣ c'') =
      (F.obj.toFunctor.map (n ⊴ᵣ f₁) ≫ g₁.hom.hom.app (n ⊙ᵣ c')) ≫
        F'.obj.toFunctor.map (n ⊴ᵣ f₂) ≫ g₂.hom.hom.app (n ⊙ᵣ c'')
    simp only [MonoidalRightAction.actionHomRight_comp, Functor.map_comp, Category.assoc,
      NatTrans.naturality_assoc]
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄} {F₁ F₂} f g h := by
    apply subcategory_hom_ext
    intro n
    show (F₁.obj.toFunctor.map (n ⊴ᵣ (f ⊗ₘ g)) ≫ h.hom.hom.app (n ⊙ᵣ (c₂ ⊗ c₄))) ≫
        F₂.obj.toFunctor.map (αᵣ n c₂ c₄).hom =
      F₁.obj.toFunctor.map (αᵣ n c₁ c₃).hom ≫ F₁.obj.toFunctor.map ((n ⊴ᵣ f) ⊵ᵣ c₃) ≫
        F₁.obj.toFunctor.map ((n ⊙ᵣ c₂) ⊴ᵣ g) ≫ h.hom.hom.app ((n ⊙ᵣ c₂) ⊙ᵣ c₄)
    have hN := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 n) f g
    simp only [MonoidalRightAction.actionHom_def, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp] at hN
    rw [Category.assoc, ← h.hom.hom.naturality, ← F₁.obj.toFunctor.map_comp_assoc, hN]
    simp only [Functor.map_comp, Category.assoc]
  actionUnitIso_hom_naturality f := by
    apply subcategory_hom_ext
    intro n
    exact f.hom.hom.naturality (ρᵣ n).hom
  whiskerLeft_actionHomLeft c _ _ f F := by
    apply subcategory_hom_ext
    intro n
    have h := congrArg F.obj.toFunctor.map (MonoidalRightAction.whiskerRight_actionHomLeft c f n)
    simp only [Functor.map_comp] at h
    exact h
  whiskerRight_actionHomLeft c f F := by
    apply subcategory_hom_ext
    intro n
    have h := congrArg F.obj.toFunctor.map (MonoidalRightAction.actionHomRight_whiskerRight f c n)
    simp only [Functor.map_comp] at h
    exact h
  associator_actionHom c₁ c₂ c₃ F := by
    apply subcategory_hom_ext
    intro n
    have h := congrArg F.obj.toFunctor.map (MonoidalRightAction.actionHom_associator c₁ c₂ c₃ n)
    simp only [Functor.map_comp] at h
    exact h
  leftUnitor_actionHom c F := by
    apply subcategory_hom_ext
    intro n
    have h := congrArg F.obj.toFunctor.map (MonoidalRightAction.actionHom_leftUnitor c n)
    simp only [Functor.map_comp] at h
    exact h
  rightUnitor_actionHom c F := by
    apply subcategory_hom_ext
    intro n
    have h := congrArg F.obj.toFunctor.map (MonoidalRightAction.actionHom_rightUnitor c n)
    simp only [Functor.map_comp] at h
    exact h

end Pre

/-- The two actions commute by the associator of module functor composition. -/
@[instance_reducible] def prePostAction
    (l : ∀ e, ∀ F : P.FullSubcategory, P (((S).obj e).comp F.obj))
    (r : ∀ F : P.FullSubcategory, ∀ d, P (F.obj.comp ((T).obj d))) :
    letI := preAction P (s := s) l
    letI := postAction P (t := t) r
    BimoduleCategory E D P.FullSubcategory := by
  letI := preAction P (s := s) l
  letI := postAction P (t := t) r
  refine BimoduleCategory.ofMiddleAssoc (C := E) (D := D) (M := P.FullSubcategory)
    (fun e F d => ObjectProperty.isoMk P (compAssoc ((S).obj e) F.obj ((T).obj d))) ?_ ?_ ?_
  · apply BimoduleCategory.middle_naturality_of_separate
    all_goals
      intros
      apply subcategory_hom_ext
      intro n
      exact (Category.comp_id (obj := M) _).trans (Category.id_comp (obj := M) _).symm
  · intro e e' F d
    apply subcategory_hom_ext
    intro n
    show _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  · intro e F d d'
    apply subcategory_hom_ext
    intro n
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ⊵ᵣ d' ≫ 𝟙 _
    simp only [MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    exact Category.id_comp (obj := M) _

end CatLib.ModuleFunctor
