/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:48:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleInjective
public import CatLib.TensorCategory.Distinguished.ProjectivePairing
public import CatLib.CategoryTheory.Abelian.ProjectiveYoneda
public import CatLib.CategoryTheory.LinearAdjunction
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Detecting the dual regular Hopf bimodule by its projective Homs

The regular comparison sends a translate of the unit to a free module.
Consequently maps into the object corresponding to the dual regular module
are exactly the linear forms on the internal Hom. This description and its
naturality continue to hold when the unit is a sum of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E] [MonoidalLeftAction E C]
  [LinearModuleCategory E C k] {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))
  (J : C × C ⥤ E) (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)

local notation "S" => Prod.sectL C (𝟙_ C) ⋙ J
local notation "A" => H (𝟙_ C)

omit [LinearModuleCategory E C k] in
@[reassoc] theorem freeLeftUnderlyingIso_natural {P Q : C} (f : P ⟶ Q) :
    (S).map f ▷ A ≫ (freeLeftUnderlyingIso h J e Q).hom =
      (freeLeftUnderlyingIso h J e P).hom ≫ (functor h).map f := by
  exact congrArg (fun m => Monad.Algebra.Hom.f m) ((freeLeftIso h J e).hom.naturality f)

variable {D : C} (a : H D ≅ ((H (𝟙_ C))ᘁ : E))

/-- Transpose a map into the object corresponding to the dual algebra.
This is the Hom form of equation (7.59). -/
def toUnit (P : C) : (P ⟶ D) ≃ (H P ⟶ 𝟙_ E) :=
  (Iso.homCongr ((leftSection J e).app P).symm (Iso.refl D)).trans <|
  ((actionAdjunction h).homEquiv ((S).obj P) D).trans <|
  (Iso.homCongr (Iso.refl _) (a ≪≫ (λ_ _).symm)).trans <|
  (tensorRightHomEquiv ((S).obj P) A ((H (𝟙_ C))ᘁ : E) (𝟙_ E)).symm.trans <|
  Iso.homCongr (freeLeftUnderlyingIso h J e P) (Iso.refl _)

omit [LinearModuleCategory E C k] in
theorem toUnit_natural {P Q : C} (f : P ⟶ Q) (g : Q ⟶ D) :
    toUnit h J e a P (f ≫ g) = (functor h).map f ≫ toUnit h J e a Q g := by
  let L := leftSection J e
  let V := freeLeftUnderlyingIso h J e
  let b := a ≪≫ (λ_ _).symm
  let adj := actionAdjunction h
  change (V P).inv ≫ (tensorRightHomEquiv _ A _ _).symm
      (𝟙 _ ≫ adj.homEquiv _ D ((L.app P).hom ≫ (f ≫ g) ≫ 𝟙 _) ≫ b.hom) ≫ 𝟙 _ =
    (functor h).map f ≫ (V Q).inv ≫ (tensorRightHomEquiv _ A _ _).symm
      (𝟙 _ ≫ adj.homEquiv _ D ((L.app Q).hom ≫ g ≫ 𝟙 _) ≫ b.hom) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  have l : (actionRight E (𝟙_ C)).map ((S).map f) ≫ (L.app Q).hom ≫ g =
      (L.app P).hom ≫ f ≫ g := L.hom.naturality_assoc f g
  have v : (V P).inv ≫ (S).map f ▷ A = (functor h).map f ≫ (V Q).inv := by
    apply (cancel_mono (V Q).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [freeLeftUnderlyingIso_natural, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← l, adj.homEquiv_naturality_left, Category.assoc, tensorRightHomEquiv_symm_naturality,
    ← Category.assoc, v, Category.assoc]
  rfl

/-- Evaluating a map from the unit under the orbit adjunction. -/
def fromUnit (P : C) : (𝟙_ E ⟶ H P) ≃ₗ[k] (𝟙_ C ⟶ P) :=
  letI : (actionRight E (𝟙_ C)).Additive := Functor.additive_of_preserves_binary_products _
  LinearAdjunction.homEquiv k (actionAdjunction h) _ P ≪≫ₗ
    Linear.homCongr k (λₗ[E] (𝟙_ C)) (Iso.refl _)

theorem fromUnit_natural {P Q : C} (f : P ⟶ Q) (g : 𝟙_ E ⟶ H P) :
    fromUnit h Q (g ≫ (functor h).map f) = fromUnit h P g ≫ f := by
  change ((λₗ[E] (𝟙_ C)).inv ≫ ((actionAdjunction h).homEquiv _ _).symm
      (g ≫ (functor h).map f)) ≫ 𝟙 _ =
    (((λₗ[E] (𝟙_ C)).inv ≫ ((actionAdjunction h).homEquiv _ _).symm g) ≫ 𝟙 _) ≫ f
  simp only [Category.comp_id, Adjunction.homEquiv_naturality_right_symm, Category.assoc]

end CatLib.HopfBimodule
