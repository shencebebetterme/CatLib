/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:20:29 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.CoefficientCrossing
public import CatLib.FusionCategory.Rigidity.DavydovYetter

/-!
# The cobar differential under evaluation

Moving a central coefficient past `FX` commutes with every central morphism.
In particular, the contraction `r d + d r = 𝟙` of the forgotten cobar complex
becomes the recursion for the alternating faces on natural cochains. Only the
forgetful splitting is used, so these formulas hold in every characteristic.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- The crossing is natural in the central coefficient `P ⟶ Q`. -/
@[reassoc] theorem cross_coefficient {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {P Q : RelativeCenter F} (f : P ⟶ Q) (R : D) (X : C) :
    (R ◁ f.f) ▷ F.obj X ≫ cross F Q R X =
      cross F P R X ≫ (R ⊗ F.obj X) ◁ f.f := by
  unfold cross
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, f.comm,
    whiskerLeft_comp, Category.assoc, associator_inv_naturality_right,
    Category.assoc, Category.assoc]

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- On a central map `f : P ⟶ Q ⊗ A`, peeling evaluates `f` by the
coefficient projection after crossing `P`. -/
@[reassoc] theorem peel_comp {P Q : RelativeCenter F} (f : P ⟶ (step k F).obj Q)
    (R : D) (X : C) :
    (R ◁ f.f) ▷ F.obj X ≫ peel k F Q R X =
      cross F P R X ≫ (R ⊗ F.obj X) ◁ (f.f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom) := by
  unfold peel
  rw [cross_coefficient_assoc F f, ← whiskerLeft_comp]

/-- At the empty prefix, peeling is the first cochain face. Its leading
crossing is exactly the half-braiding `β_P(X)`. -/
@[reassoc] theorem peel_central {P Q : RelativeCenter F} (f : P ⟶ (step k F).obj Q)
    (X : C) :
    (f.f ≫ (λ_ _).inv) ▷ F.obj X ≫ peel k F Q (𝟙_ D) X =
      (P.2.β X).hom ≫ F.obj X ◁ ((f.f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom) ≫
        (λ_ Q.1).inv) ≫ (α_ (F.obj X) (𝟙_ D) Q.1).inv ≫
          ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv) ▷ Q.1 := by
  rw [leftUnitor_inv_naturality, comp_whiskerRight, Category.assoc, peel_comp k F f]
  unfold cross
  monoidal

variable [Preadditive D] [MonoidalPreadditive D] (Q : RelativeCenter F)

local notation "T" => Cobar.term (step k F) Q
local notation "d" => Cobar.d Q (point k F)

/-- In degree zero, the inserted point is retracted by `p : A ⟶ 𝟙`,
leaving just the crossing of `Q`. -/
@[reassoc] theorem peel_d_zero (R : D) (X : C) :
    (R ◁ (d 0).f) ▷ F.obj X ≫ peel k F Q R X = cross F Q R X := by
  have h : (d 0).f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom = 𝟙 Q.1 :=
    (forgetSplitting k F).retract Q
  erw [peel_comp k F (d 0), h, whiskerLeft_id, Category.comp_id]
  rfl

/-- At the next degree, `dₙ₊₁ r = 𝟙 - r dₙ` gives the crossing face
minus the differential on the remaining cobar factors. -/
@[reassoc] theorem peel_d_succ (n : ℕ) (R : D) (X : C) :
    (R ◁ (d (n+1)).f) ▷ F.obj X ≫ peel k F (T (n+1)) R X =
      cross F (T (n+1)) R X - peel k F (T n) R X ≫ (R ⊗ F.obj X) ◁ (d n).f := by
  have h : (((T n).1 ◁ projection k F ≫ (ρ_ (T n).1).hom) ≫ (d n).f :
      (T (n+1)).1 ⟶ (T (n+1)).1) +
      ((d (n+1)).f ≫ (T (n+1)).1 ◁ projection k F ≫ (ρ_ (T (n+1)).1).hom) =
        𝟙 (T (n+1)).1 := (forgetSplitting k F).contract Q n
  apply eq_sub_of_add_eq'
  erw [peel_comp k F (d (n+1)), peel, Category.assoc, ← whiskerLeft_comp,
    ← Preadditive.comp_add, ← MonoidalPreadditive.whiskerLeft_add, h,
    whiskerLeft_id, Category.comp_id]

end CatLib.DavydovYetter
