/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:13:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaRestriction
public import CatLib.TensorCategory.Module.DualLinear

/-! # Restriction and the tensor product of module endofunctors (EGNO 7.12.18)

Restriction acts identically on underlying functors and transformations.
The comparison for composition is therefore the identity at every object.
The acting tensor functor need not be an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] (M N : Type*) [Category* M] [Category* N]
    [MonoidalLeftAction B M] [MonoidalLeftAction B N]
    (k : Type*) [Field k] [Abelian M] [Linear k M] [Abelian N] [Linear k N]

section Linearity

instance actionLeft_additive [∀ X : B, (actionLeft N X).Additive] (X : A) :
    letI := action e N
    (actionLeft N X).Additive :=
  inferInstanceAs (actionLeft N (e.obj X)).Additive

instance actionLeft_linear [∀ X : B, (actionLeft N X).Linear k] (X : A) :
    letI := action e N
    (actionLeft N X).Linear k :=
  inferInstanceAs ((actionLeft N (e.obj X)).Linear k)

variable [∀ X : B, (actionLeft N X).Additive]

instance restrictionExact_additive :
    letI := action e M
    letI := action e N
    (restrictionExact e M N k).Additive := by
  let := action e M
  let := action e N
  constructor
  intro F G f g
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  rfl

instance restrictionExact_linear [∀ X : B, (actionLeft N X).Linear k] :
    letI := action e M
    letI := action e N
    (restrictionExact e M N k).Linear k := by
  let := action e M
  let := action e N
  constructor
  intro F G f r
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  rfl

end Linearity

/-- The unit comparison identifies the two identity module functors. -/
def restrictionUnitIso :
    letI := action e M
    𝟙_ (RightExactModuleFunctor A M M k) ≅
      (restrictionExact e M M k).obj (𝟙_ (RightExactModuleFunctor B M M k)) := by
  letI := action e M
  refine ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := ModuleFunctor.id A M)
    (G := restrict e (ModuleFunctor.id B M)) (Iso.refl (𝟭 M)) ?_ ?_) <;>
    intro a m <;> change _ ≫ 𝟙 _ = a ⊴ₗ (𝟙 m) ≫ _ <;>
    rw [Category.comp_id, actionHomRight_id, Category.id_comp] <;> rfl

/-- Restriction commutes with composition in diagrammatic order. -/
instance restrictionExact_monoidal : (restrictionExact e M M k).Monoidal := by
  letI := action e M
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := restrictionUnitIso e M k
    μIso F G := ObjectProperty.isoMk _ (compIso e F.obj G.obj)
    μIso_hom_natural_left := by
      intro F G f H
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change H.obj.toFunctor.map (f.hom.hom.app m) ≫ 𝟙 _ = 𝟙 _ ≫ H.obj.toFunctor.map (f.hom.hom.app m)
      simp
    μIso_hom_natural_right := by
      intro F G H f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change f.hom.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.app _
      simp
    associativity := by
      intro F G H
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change H.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := by
      intro F
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = F.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp
    right_unitality := by
      intro F
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp }

end CatLib.RestrictAction
