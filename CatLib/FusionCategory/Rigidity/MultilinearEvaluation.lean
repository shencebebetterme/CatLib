/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:21:16 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.MultilinearCochains
public import CatLib.FusionCategory.Rigidity.CoefficientCrossing

/-!
# Iterated evaluation of the relative cochain end

Evaluate one end factor at each argument. The construction respects
linear combinations, parameter changes and left whiskering.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Multilinear
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (B : RelativeCenter F) {n : ℕ} {P R P' R' : D}

local notation "T" => Cobar.term (step k F) B

/-- Evaluate one end factor on the first argument. -/
abbrev oneStep (g : P ⟶ R ⊗ (T (n+1)).1) (X : C) :
    P ⊗ F.obj X ⟶ (R ⊗ F.obj X) ⊗ (T n).1 :=
  g ▷ F.obj X ≫ peel k F (T n) R X

/-- Each successive evaluation removes an end factor from the output. -/
def expand : {n : ℕ} → {P R : D} → (P ⟶ R ⊗ (T n).1) → Family F n P R B.1
  | 0, _, _, g => fun _ => g
  | _+1, _, _, g => fun w => expand (oneStep k F B g w.1) w.2

theorem expand_change (a : P' ⟶ P) (b : R ⟶ R') (g : P ⟶ R ⊗ (T n).1) :
    expand k F B (n := n) (a ≫ g ≫ b ▷ (T n).1) = change a b (expand k F B g) := by
  induction n generalizing P R P' R' with
  | zero => rfl
  | succ n ih =>
    funext w
    refine Eq.trans ?_ (congrFun (ih (a ▷ F.obj w.1) (b ▷ F.obj w.1) (oneStep k F B g w.1)) w.2)
    have eq : oneStep k F B (n := n) (a ≫ g ≫ b ▷ (T (n+1)).1) w.1 =
        a ▷ F.obj w.1 ≫ oneStep k F B g w.1 ≫ (b ▷ F.obj w.1) ▷ (T n).1 := by
      simp only [oneStep, comp_whiskerRight, Category.assoc, peel_naturality]
    exact congrFun (congrArg (expand k F B (n := n)) eq) w.2

theorem expand_prepend (W : D) (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (g : P ⟶ R ⊗ (T n).1) :
    expand k F B (n := n) (a ≫ W ◁ g ≫ (α_ W R (T n).1).inv ≫ b ▷ (T n).1) =
      prepend W a b (expand k F B g) := by
  induction n generalizing P R P' R' with
  | zero => rfl
  | succ n ih =>
    funext w
    let X := w.1
    refine Eq.trans ?_ (congrFun (ih (a ▷ F.obj X ≫ (α_ W P _).hom)
      ((α_ W R _).inv ≫ b ▷ F.obj X) (oneStep k F B g X)) w.2)
    have eq : oneStep k F B (n := n)
        (a ≫ W ◁ g ≫ (α_ W R (T (n+1)).1).inv ≫ b ▷ (T (n+1)).1) X =
        (a ▷ F.obj X ≫ (α_ W P _).hom) ≫ W ◁ oneStep k F B g X ≫
        (α_ W (R ⊗ F.obj X) (T n).1).inv ≫ ((α_ W R _).inv ≫ b ▷ F.obj X) ▷ (T n).1 := by
      simp only [oneStep, comp_whiskerRight, Category.assoc, peel_naturality,
        peel_prefix_assoc, associator_naturality_middle_assoc, whiskerLeft_comp]
    exact congrFun (congrArg (expand k F B (n := n)) eq) w.2

section Linear
variable [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]

/-- The evaluation map is linear before imposing naturality. -/
def expandLinear (n : ℕ) (P R : D) :
    (P ⟶ R ⊗ (T n).1) →ₗ[k] Family F n P R B.1 where
  toFun := expand k F B
  map_add' g h := by
    induction n generalizing P R with
    | zero => rfl
    | succ n ih =>
      funext w
      have eq : oneStep k F B (g + h) w.1 = oneStep k F B g w.1 + oneStep k F B h w.1 := by
        simp [oneStep, Preadditive.add_comp]
      exact congrFun ((congrArg (expand k F B (n := n)) eq).trans (ih _ _ _ _)) w.2
  map_smul' c g := by
    induction n generalizing P R with
    | zero => rfl
    | succ n ih =>
      funext w
      have eq : oneStep k F B (c • g) w.1 = c • oneStep k F B g w.1 := by
        simp [oneStep]
      exact congrFun ((congrArg (expand k F B (n := n)) eq).trans (ih _ _ _)) w.2

end Linear

end CatLib.DavydovYetter.Multilinear
