/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:57:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedCentralTranslations

/-!
# The two outer action squares for a central comparison

For the contraction `χ_Z(m,n)` through `F(Z)`, the left square follows
from the left action on the first leg, and the right square from the right
action on the second leg. The interchange of the outer actions moves
the remaining lineator through each square.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {C D E M N P : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (h : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E))
    (Z : Center C)
local notation "z" => Sigma.fst (F.obj Z)
local notation "w" => Sigma.fst (G.obj (F.obj Z))

variable (B) in
@[reassoc] theorem first_contract {m p r : M} {n q : N} (d : D)
    (f : m ⟶ p ⊙ᵣ d) (g : d ⊙ₗ n ⟶ q) (a : r ⟶ m) :
    (B.first n).map a ≫ B.contract d f g = B.contract d (a ≫ f) g := by
  rw [contract_eq, contract_eq, (B.first n).map_comp, Category.assoc]

variable (B) in
@[reassoc] theorem contract_second {m p : M} {n q s : N} (d : D)
    (f : m ⟶ p ⊙ᵣ d) (g : d ⊙ₗ n ⟶ q) (b : q ⟶ s) :
    B.contract d f g ≫ (B.second p).map b = B.contract d f (g ≫ b) := by
  rw [contract_eq, contract_eq, (B.second p).map_comp, Category.assoc, Category.assoc]

namespace OuterActions
@[reassoc] theorem outer_interchange (X : C) (m : M) (n : N) (Y : E) :
    μₗ (actionRight P Y) X (B.toFunctor.obj (m,n)) ≫ (A.leftIso X m n).hom ⊵ᵣ Y ≫
      (A.rightIso (X ⊙ₗ m) n Y).hom =
      X ⊴ₗ (A.rightIso m n Y).hom ≫ (A.leftIso X m (n ⊙ᵣ Y)).hom :=
  A.interchange X m n Y

/-- Naturality of the central transport in the object of `Z(C)`. -/
theorem centralIso_center {W : Center C} (a : Z ⟶ W) (m : M) (n : N) :
    a.f ⊵ₗ B.toFunctor.obj (m,n) ≫ (A.centralIso e h W m n).hom =
      (A.centralIso e h Z m n).hom ≫ B.toFunctor.obj (m,n) ⊴ᵣ (G.map (F.map a)).f := by
  let := A.leftLinear n
  let := A.rightLinear m
  apply (cancel_mono (A.rightIso m n (G.obj (F.obj W)).1).hom).mp
  have l : a.f ⊵ₗ B.toFunctor.obj (m,n) ≫ (A.leftIso W.1 m n).hom =
      (A.leftIso Z.1 m n).hom ≫ (B.first n).map (a.f ⊵ₗ m) := μₗ_naturality_left (B.first n) a.f m
  have r : B.toFunctor.obj (m,n) ⊴ᵣ (G.map (F.map a)).f ≫
      (A.rightIso m n (G.obj (F.obj W)).1).hom =
      (A.rightIso m n w).hom ≫ (B.second m).map (n ⊴ᵣ (G.map (F.map a)).f) :=
    μᵣ_naturality_right (B.second m) n (G.map (F.map a)).f
  rw [Category.assoc, Category.assoc, centralIso_right, r, centralIso_right_assoc]
  erw [reassoc_of% l, first_contract, contract_second, e.naturality_center a]
  exact congrArg ((A.leftIso Z.1 m n).hom ≫ ·)
    ((B.contract_dinatural (F.map a).f (e.iso Z m).hom (h.iso (F.obj W) n).hom).trans
      (congrArg (B.contract z (e.iso Z m).hom) (h.naturality_center (F.map a) n)))

/-- The left action square on a pure tensor. -/
theorem centralIso_left (X : C) (m : M) (n : N) :
    Z.1 ⊴ₗ (A.leftIso X m n).hom ≫ (A.centralIso e h Z (X ⊙ₗ m) n).hom =
      (centralActionIso Z X (B.toFunctor.obj (m,n))).hom ≫
        X ⊴ₗ (A.centralIso e h Z m n).hom ≫ μₗ (actionRight P w) X (B.toFunctor.obj (m,n)) ≫
          (A.leftIso X m n).hom ⊵ᵣ w := by
  let := A.leftLinear n
  apply (cancel_mono (A.rightIso (X ⊙ₗ m) n w).hom).mp
  simp only [Category.assoc, centralIso_right, outer_interchange]
  erw [← MonoidalLeftAction.actionHomRight_comp_assoc, centralIso_right,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc (X ⊴ₗ _), left_contract, e.left,
    ← first_contract, centralActionIso_lineator_assoc Z X (B.first n) m]
  rfl


/-- The right action square on pure tensors, with the two right lineators
inserted to express the crossing inside `B(m,−)`. -/
theorem centralIso_right_action (Y : E) (m : M) (n : N) :
    Z.1 ⊴ₗ (A.rightIso m n Y).hom ≫ (A.centralIso e h Z m (n ⊙ᵣ Y)).hom ≫
      (A.rightIso m (n ⊙ᵣ Y) w).hom ≫
        (B.second m).map ((αᵣ n Y w).inv ≫ n ⊴ᵣ ((G.obj (F.obj Z)).2.β Y).inv) =
    μₗ (actionRight P Y) Z.1 (B.toFunctor.obj (m,n)) ≫ (A.centralIso e h Z m n).hom ⊵ᵣ Y ≫
      (A.rightIso m n w).hom ⊵ᵣ Y ≫ (A.rightIso m (n ⊙ᵣ w) Y).hom ≫
        (B.second m).map (αᵣ n w Y).inv := by
  rw [centralIso_right_assoc, ← outer_interchange_assoc,
    ← comp_actionHomLeft_assoc, centralIso_right, comp_actionHomLeft, Category.assoc]
  erw [right_contract_assoc, contract_second, contract_second, h.right_crossing,
    Category.assoc]

end OuterActions
end CatLib.BalancedBifunctor
