/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:03:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreLineator

/-! # Naturality of the source comparison of internal Homs -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [MonoidalLeftAction C M]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))

/-- The internal Hom of a translated source in the chosen coordinates. -/
abbrev source (X : C) (m n : M) : H (X ⊙ₗ m) n ≅ H m n ⊗ Xᘁ :=
  (h m n).actSourceIso X (Xᘁ) (h _ n)

theorem source_eq {X T : C} {m n : M} (a : T ⟶ H (X ⊙ₗ m) n) :
    a ≫ (source h X m n).hom =
      tensorRightHomEquiv T X (Xᘁ) (H m n)
        ((actingHomEquiv (h m n) _).symm ((αₗ T X m).hom ≫
          actingHomEquiv (h (X ⊙ₗ m) n) T a)) := by
  simpa only [Equiv.symm_apply_apply] using
    actSource_transpose h (actingHomEquiv (h (X ⊙ₗ m) n) T a)

theorem source_pre (X : C) {m l : M} (n : M) (f : m ⟶ l) :
    precompose (h _ n) (h _ n) (X ⊴ₗ f) ≫ (source h X m n).hom =
      (source h X l n).hom ≫ (precompose (h m n) (h l n) f) ▷ (Xᘁ) := by
  let T := H (X ⊙ₗ l) n
  apply (cancel_epi (𝟙 T)).mp
  rw [← assoc,← assoc (𝟙 T) (source h X l n).hom,source_eq,source_eq,
    ← tensorRightHomEquiv_naturality,homEquiv_precompose]
  congr 1
  apply (actingHomEquiv (h m n) _).injective
  rw [Equiv.apply_symm_apply,homEquiv_precompose,Equiv.apply_symm_apply]
  simp
  rfl

theorem curry_left {X Y T U : C} (f : X ⟶ Y) (g : T ⊗ Y ⟶ U) :
    tensorRightHomEquiv T X (Xᘁ) U (T ◁ f ≫ g) =
      tensorRightHomEquiv T Y (Yᘁ) U g ≫ U ◁ fᘁ := by
  apply (tensorRightHomEquiv T X (Xᘁ) U).symm.injective
  rw [Equiv.symm_apply_apply]
  conv_lhs => rhs; rw [← (tensorRightHomEquiv T Y (Yᘁ) U).symm_apply_apply g]
  generalize tensorRightHomEquiv T Y (Yᘁ) U g = u
  dsimp [tensorRightHomEquiv]
  rw [comp_whiskerRight,assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,rightAdjointMate_comp_evaluation]
  rw [whisker_exchange_assoc,associator_naturality_right_assoc,← whiskerLeft_comp_assoc]

theorem source_act {X Y : C} (m n : M) (f : X ⟶ Y) :
    precompose (h _ n) (h _ n) (f ⊵ₗ m) ≫ (source h X m n).hom =
      (source h Y m n).hom ≫ H m n ◁ fᘁ := by
  let T := H (Y ⊙ₗ m) n
  apply (cancel_epi (𝟙 T)).mp
  rw [← assoc,← assoc (𝟙 T) (source h Y m n).hom,source_eq,source_eq,← curry_left,
    homEquiv_precompose]
  congr 1
  apply (actingHomEquiv (h m n) _).injective
  have e {U V : C} (g : U ⟶ V) (v : V ⟶ H m n) :
      actingHomEquiv (h m n) U (g ≫ v) = g ⊵ₗ m ≫ actingHomEquiv (h m n) V v :=
    (h m n).homEquiv_comp g v
  rw [Equiv.apply_symm_apply,e,Equiv.apply_symm_apply]
  simp
  rfl

end CatLib.ActionEnd.Serre
