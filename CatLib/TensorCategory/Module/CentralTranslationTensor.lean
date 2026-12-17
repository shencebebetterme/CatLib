/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:52:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularCentralComparison

/-!
# Right action formulas for center comparisons

For `F : Z(C) ⥤ Z(D)`, the center of the reversed tensor product is an
intermediate convention. These identities express a comparison
`χ_Z(m) : Z · m ≅ m · F(Z)` in the original tensor order. In particular,
moving a product `Z ⊗ W` through `m` amounts to moving `W`, then `Z`, and
applying the tensorator of `F`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralTranslationComparison
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false

variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] {F : Center C ⥤ Center D} [F.Monoidal]
    (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))

/-- Moving `Z` past `m · d` uses the inverse crossing of `F(Z)` with `d`. -/
@[reassoc] theorem right_crossing (Z : Center C) (d : D) (m : M) :
    (e.iso Z (m ⊙ᵣ d)).hom ≫ (αᵣ m d (F.obj Z).1).inv ≫ m ⊴ᵣ ((F.obj Z).2.β d).inv =
      μₗ (actionRight M d) Z.1 m ≫ (e.iso Z m).hom ⊵ᵣ d ≫ (αᵣ m (F.obj Z).1 d).inv := by
  apply (cancel_mono (αᵣ m (F.obj Z).1 d).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact e.right Z (mop d) m

/-- Equivalently, move `Z` past `m`, then cross `F(Z)` with `d`. -/
@[reassoc] theorem right_action (Z : Center C) (d : D) (m : M) :
    (e.iso Z (m ⊙ᵣ d)).hom ≫ (αᵣ m d (F.obj Z).1).inv =
      μₗ (actionRight M d) Z.1 m ≫ (e.iso Z m).hom ⊵ᵣ d ≫
        (αᵣ m (F.obj Z).1 d).inv ≫ m ⊴ᵣ ((F.obj Z).2.β d).hom := by
  have h := congrArg (· ≫ m ⊴ᵣ ((F.obj Z).2.β d).hom) (e.right_crossing Z d m)
  simpa using h

/-- The tensor constraint expressed using the right action of `D`.
The reversed half-braiding cancels the crossing from the right action. -/
@[reassoc] theorem tensor_action (Z W : Center C) (m : M) :
    (αₗ Z.1 W.1 m).inv ≫ (e.iso (Z ⊗ W) m).hom =
      Z.1 ⊴ₗ (e.iso W m).hom ≫ μₗ (actionRight M (F.obj W).1) Z.1 m ≫
        (e.iso Z m).hom ⊵ᵣ (F.obj W).1 ≫ (αᵣ m (F.obj Z).1 (F.obj W).1).inv ≫
        m ⊴ᵣ (μ F Z W).f := by
  rw [e.tensor]
  have t : (μ (F ⋙ CenterOpposite.functor D) Z W).f.unmop =
      ((F.obj Z).2.β (F.obj W).1).inv ≫ (μ F Z W).f := by
    rw [comp_μ, Center.comp_f, unmop_comp, CenterOpposite.μ_unmop]
    rfl
  change Z.1 ⊴ₗ (e.iso W m).hom ≫ (e.iso Z (m ⊙ᵣ (F.obj W).1)).hom ≫
    (αᵣ m (F.obj W).1 (F.obj Z).1).inv ≫ m ⊴ᵣ (μ (F ⋙ CenterOpposite.functor D) Z W).f.unmop = _
  rw [t, actionHomRight_comp, e.right_crossing_assoc]


/-- Construct a comparison using only actions of `C` and `D` and the tensorator
of `F`. This avoids any calculation in the reversed tensor category. -/
def ofRightAction (i : ∀ (Z : Center C) (m : M), Z.1 ⊙ₗ m ≅ m ⊙ᵣ (F.obj Z).1)
    (nat : ∀ (Z : Center C) {m n : M} (f : m ⟶ n), Z.1 ⊴ₗ f ≫ (i Z n).hom =
      (i Z m).hom ≫ f ⊵ᵣ (F.obj Z).1)
    (natZ : ∀ {Z W : Center C} (f : Z ⟶ W) (m : M), f.f ⊵ₗ m ≫ (i W m).hom =
      (i Z m).hom ≫ m ⊴ᵣ (F.map f).f)
    (left : ∀ (Z : Center C) (X : C) (m : M), (i Z (X ⊙ₗ m)).hom =
      (centralActionIso Z X m).hom ≫ X ⊴ₗ (i Z m).hom ≫ μₗ (actionRight M (F.obj Z).1) X m)
    (right : ∀ (Z : Center C) (d : D) (m : M),
      (i Z (m ⊙ᵣ d)).hom ≫ (αᵣ m d (F.obj Z).1).inv ≫ m ⊴ᵣ ((F.obj Z).2.β d).inv =
        μₗ (actionRight M d) Z.1 m ≫ (i Z m).hom ⊵ᵣ d ≫ (αᵣ m (F.obj Z).1 d).inv)
    (tensor : ∀ (Z W : Center C) (m : M),
      (αₗ Z.1 W.1 m).inv ≫ (i (Z ⊗ W) m).hom =
        Z.1 ⊴ₗ (i W m).hom ≫ μₗ (actionRight M (F.obj W).1) Z.1 m ≫
          (i Z m).hom ⊵ᵣ (F.obj W).1 ≫ (αᵣ m (F.obj Z).1 (F.obj W).1).inv ≫
          m ⊴ᵣ (μ F Z W).f) :
    CentralTranslationComparison M (F ⋙ CenterOpposite.functor D) where
  iso := i
  naturality := nat
  naturality_center := natZ
  left := left
  right Z d m := by
    have h := congrArg (· ≫ (αᵣ m (F.obj Z).1 d.unmop).hom) (right Z d.unmop m)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  tensor Z W m := by
    rw [tensor]
    change _ = Z.1 ⊴ₗ (i W m).hom ≫ (i Z (m ⊙ᵣ (F.obj W).1)).hom ≫
      (αᵣ m (F.obj W).1 (F.obj Z).1).inv ≫ m ⊴ᵣ (μ (F ⋙ CenterOpposite.functor D) Z W).f.unmop
    rw [comp_μ, Center.comp_f, unmop_comp, CenterOpposite.μ_unmop, actionHomRight_comp,
      reassoc_of% right]
    rfl

end CatLib.CentralTranslationComparison
