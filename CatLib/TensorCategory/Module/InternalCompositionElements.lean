/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:33:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalEnd

/-! # Internal composition on generalized elements

Under the internal Hom adjunction, the product of elements of degrees U and V
is the composite (U ⊗ V) · m ≅ U · (V · m) → U · n → p.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  {m n p : M} {A B D U V : C}

/-- Evaluating the product a⋅b gives the composite of the two evaluations,
after applying the action associator (UV)·m ≅ U·(V·m). -/
theorem homEquiv_composition (g : ModuleInternalHom C n p A) (f : ModuleInternalHom C m n B)
    (h : ModuleInternalHom C m p D) (a : U ⟶ A) (b : V ⟶ B) :
    h.homEquiv ((a ⊗ₘ b) ≫ composition g f h) =
      (αₗ U V m).hom ≫ U ⊴ₗ (f.homEquiv b) ≫ g.homEquiv a := by
  rw [h.homEquiv_eq, g.homEquiv_eq, f.homEquiv_eq]
  change ((a ⊗ₘ b) ≫ composition g f h) ⊵ₗ m ≫ h.eval =
    (αₗ U V m).hom ≫ U ⊴ₗ (b ⊵ₗ m ≫ f.eval) ≫ a ⊵ₗ n ≫ g.eval
  rw [comp_actionHomLeft, Category.assoc, composition_eval]
  have naturality := actionAssocIso_hom_naturality a b (𝟙 m)
  simp only [actionHom_id] at naturality
  rw [← Category.assoc, naturality, Category.assoc, actionHom_def',
    Category.assoc, ← action_exchange_assoc, actionHomRight_comp, Category.assoc]

/-- If the two evaluated elements are isomorphisms, so is their evaluated product. -/
theorem isIso_homEquiv_composition (g : ModuleInternalHom C n p A) (f : ModuleInternalHom C m n B)
    (h : ModuleInternalHom C m p D) (a : U ⟶ A) (b : V ⟶ B)
    [IsIso (g.homEquiv a)] [IsIso (f.homEquiv b)] :
    IsIso (h.homEquiv ((a ⊗ₘ b) ≫ composition g f h)) := by
  rw [homEquiv_composition]
  let b' : V ⊙ₗ m ⟶ n := f.homEquiv b
  let a' : U ⊙ₗ n ⟶ p := g.homEquiv a
  let : IsIso b' := inferInstanceAs (IsIso (f.homEquiv b))
  let : IsIso a' := inferInstanceAs (IsIso (g.homEquiv a))
  change IsIso ((αₗ U V m).hom ≫ (actionLeft M U).map b' ≫ a')
  exact ((αₗ U V m) ≪≫ (actionLeft M U).mapIso (asIso b') ≪≫ asIso a').isIso_hom

end CatLib.ModuleInternalHom
