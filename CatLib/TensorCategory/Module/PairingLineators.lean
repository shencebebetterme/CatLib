/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:22:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedCentralTranslations
public import CatLib.TensorCategory.Module.InducedLineators
public import CatLib.TensorCategory.Module.BalancedSlices
public import CatLib.TensorCategory.Module.RightLinearOpposite

/-! # The two comparison lineators on balanced pairs

For any balanced comparison `i : J(B(m,n)) ≅ B'(m,n)`, moving the
actions across `i` defines lineators at each pair. Their naturality
includes the balancing arrows, by naturality for contractions.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C D E M N X Z : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* X] [Category* Z]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C X] [MonoidalRightAction E X]
    [MonoidalLeftAction C Z] [MonoidalRightAction E Z]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X] [BimoduleCategory C E Z]
    {B : BalancedBifunctor D M N X} {B' : BalancedBifunctor D M N Z}
    (b : B.OuterActions C E) (b' : B'.OuterActions C E)
    (J : X ⥤ Z) (i : B.postcompose J ≅ B')

/-- The second-variable slice `B(m,−)` as a module functor over `Eᴹᵒᵖ`. -/
def OuterActions.rightSlice (m : M) : ModuleFunctor Eᴹᵒᵖ N X :=
  let := b.rightLinear m
  ModuleFunctor.ofRightLinear E (B.second m)

local notation "l" n:max => fun m => Iso.app (forget.mapIso i) (m,n)
local notation "r" m:max => fun n => Iso.app (forget.mapIso i) (m,n)
local notation "x" m:max n:max => B.toFunctor.obj (m,n)
local notation "L" => MonoidalLeftAction.actionLeft X
local notation "R" => MonoidalRightAction.actionRight X

omit [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X] [BimoduleCategory C E Z] in
/-- A balanced comparison is natural for an arbitrary contraction through `d`. -/
theorem comparison_contract {m p : M} {n q : N} (d : D) (f : m ⟶ p ⊙ᵣ d) (g : d ⊙ₗ n ⟶ q) :
    J.map (B.contract d f g) ≫ i.hom.hom.app (p,q) = i.hom.hom.app (m,n) ≫ B'.contract d f g := by
  rw [← B.postcompose_contract]
  exact i.hom.contract_naturality d f g

/-- Proposed left lineator on a pure pair. -/
def pairLeft (A : C) (m : M) (n : N) : A ⊙ₗ J.obj (x m n) ≅ J.obj (A ⊙ₗ (x m n)) :=
  ModuleFunctor.inducedLineator J (b.leftSlice n) (b'.leftSlice n) (l n) A m

/-- Proposed right lineator on a pure pair. -/
def pairRight (A : E) (m : M) (n : N) : J.obj (x m n) ⊙ᵣ A ≅ J.obj ((x m n) ⊙ᵣ A) :=
  ModuleFunctor.inducedLineator J (b.rightSlice m) (b'.rightSlice m) (r m) (mop A) n

/-- The left lineators are natural in both variables and respect the balancing. -/
def pairLeftIso (A : C) : B.postcompose (J ⋙ MonoidalLeftAction.actionLeft Z A) ≅ B.postcompose ((L) A ⋙ J) :=
  isoMk (NatIso.ofComponents (fun y => pairLeft b b' J i A y.1 y.2) (by
    rintro ⟨m,n⟩ ⟨p,q⟩ f
    exact ModuleFunctor.inducedLineator_naturality J (b.leftSlice n) (b'.leftSlice n) (l n)
      (F' := b.leftSlice q) (G' := b'.leftSlice q) (l q) (m := m) (n := p) A _ _ _ _
      (i.hom.hom.naturality f) (i.hom.hom.naturality ((A ⊴ₗ f.1) ×ₘ f.2))
      (b.left_map f.1 f.2 A) (b'.left_map f.1 f.2 A))) (by
    intro m d n
    exact ModuleFunctor.inducedLineator_naturality J (b.leftSlice n) (b'.leftSlice n) (l n)
      (F' := b.leftSlice (d ⊙ₗ n)) (G' := b'.leftSlice (d ⊙ₗ n)) (l (d ⊙ₗ n))
      (m := m ⊙ᵣ d) (n := m) A _ _ _ _ (i.hom.comm m d n)
      (comparison_contract J i d (μₗ (MonoidalRightAction.actionRight M d) A m) (𝟙 (d ⊙ₗ n)))
      (b.left_balance m d n A) (b'.left_balance m d n A))

/-- The right lineators are natural in both variables and respect the balancing. -/
def pairRightIso (A : E) : B.postcompose (J ⋙ MonoidalRightAction.actionRight Z A) ≅ B.postcompose ((R) A ⋙ J) :=
  isoMk (NatIso.ofComponents (fun y => pairRight b b' J i A y.1 y.2) (by
    rintro ⟨m,n⟩ ⟨p,q⟩ f
    exact ModuleFunctor.inducedLineator_naturality J (b.rightSlice m) (b'.rightSlice m) (r m)
      (F' := b.rightSlice p) (G' := b'.rightSlice p) (r p) (m := n) (n := q) (mop A) _ _ _ _
      (i.hom.hom.naturality f) (i.hom.hom.naturality (f.1 ×ₘ (f.2 ⊵ᵣ A)))
      (b.right_map f.1 f.2 A) (b'.right_map f.1 f.2 A))) (by
    intro m d n
    exact ModuleFunctor.inducedLineator_naturality J (b.rightSlice (m ⊙ᵣ d))
      (b'.rightSlice (m ⊙ᵣ d)) (r (m ⊙ᵣ d)) (F' := b.rightSlice m) (G' := b'.rightSlice m) (r m)
      (m := n) (n := d ⊙ₗ n) (mop A) _ _ _ _ (i.hom.comm m d n)
      (comparison_contract J i d (𝟙 (m ⊙ᵣ d)) (μₗ (MonoidalRightAction.actionRight N A) d n))
      (b.right_balance m d n A) (b'.right_balance m d n A))

end CatLib.BalancedBifunctor
