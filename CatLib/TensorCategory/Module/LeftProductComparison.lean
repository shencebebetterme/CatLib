/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:19:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.LeftSlices
public import CatLib.TensorCategory.Module.LineatorTransport

/-! # Transport of a relative product along a left module equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.LeftSlices
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe u v

variable {k : Type*} [Field k] {C D M N N' : Type*} [Category* C] [Category* D]
    [Category* M] [Category* N] [Category* N'] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [MonoidalLeftAction D N] [MonoidalLeftAction D N']
    {X Z : Type u} [Category.{v} X] [Category.{v} Z]
    [MonoidalLeftAction C X] [MonoidalLeftAction C Z]
    [Abelian M] [Abelian N] [Abelian N'] [Abelian X] [Abelian Z]
    [Linear k M] [Linear k N] [Linear k N'] [Linear k X] [Linear k Z]
    {T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := X) k}
    {U : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N') (P := Z) k}
    (b : T.tensor.obj.LeftSlices C) (s : U.tensor.obj.LeftSlices C)

local notation "J" => ModuleEquivalence.refl Dᴹᵒᵖ M
local instance : (J).toFunctor.Linear k := inferInstanceAs ((𝟭 M).Linear k)
local notation "B" => U.tensor.obj
section
attribute [local instance] ModuleFunctor.toRightLinear
variable (F : ModuleFunctor D N N')
local notation "V" => U.tensor.obj.precompose (ModuleFunctor.toFunctor (ModuleFunctor.id Dᴹᵒᵖ M)) F.toFunctor

omit [Abelian N] [Linear k N] in
theorem pulled_balance (m : M) (d : D) (n : N) :
    ((V).balance m d n).hom =
      ((B).balance m d (F.toFunctor.obj n)).hom ≫ ((B).second m).map (μₗ F.toFunctor d n) := by
  change ((B).first (F.toFunctor.obj n)).map (𝟙 (m ⊙ᵣ d)) ≫ _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

omit [Abelian N] [Linear k N] in
theorem first_map (n : N) {m p : M} (f : m ⟶ p) :
    ((V).first n).map f = ((B).first (F.toFunctor.obj n)).map f := by
  change (B).toFunctor.map (f ×ₘ F.toFunctor.map (𝟙 n)) = _
  rw [F.toFunctor.map_id]
  rfl

omit [Abelian N] [Linear k N] in
include s in
theorem slice (n : N) :
    ∃ l : ((V).first n).LeftLinear C, letI := l; ∀ A m,
      μₗ ((V).first n) A m = (s.leftIso A m (F.toFunctor.obj n)).hom := by
  let G := s.leftSlice (F.toFunctor.obj n)
  let e : G.toFunctor ≅ (V).first n :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro m p f
      rw [first_map, Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl)
  refine ⟨ModuleFunctor.transportLinear C e, fun A m => ?_⟩
  change A ⊴ₗ 𝟙 (G.toFunctor.obj m) ≫ μₗ G.toFunctor A m ≫ 𝟙 _ = _
  rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id]

/-- The lineators on the first variable commute with the pulled-back balancing. -/
def pullFunctor : (V).LeftSlices C := by
  choose l hl using s.slice F
  refine { leftLinear := l, left_naturality := ?_, balance_left := ?_ }
  · intro A m n q g
    rw [hl, hl]
    exact s.left_naturality A m (F.toFunctor.map g)
  · intro A m d n
    rw [hl, hl, first_map, pulled_balance, pulled_balance, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    erw [s.left_naturality A m (μₗ F.toFunctor d n), reassoc_of% s.balance_left A m d (F.toFunctor.obj n)]

end

variable (F : ModuleEquivalence D N N') [F.toFunctor.Linear k]
local notation "V" => U.ofSourceEquivalence (J) F

def pull : (V).tensor.obj.LeftSlices C := s.pullFunctor F.toModuleFunctor

/-- An equivalence of the second inputs induces a module equivalence on products. -/
def compare (left : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (left' : ∀ A : C, rightExactLinear k Z Z (MonoidalLeftAction.actionLeft Z A)) :
    ModuleEquivalence C X Z := by
  let e := T.comparison (V)
  let h : rightExactLinear k X Z e.functor := ⟨inferInstanceAs (PreservesFiniteColimits e.functor), inferInstance⟩
  let l := (b.exists_pair_left (s.pull F) e.functor h (T.comparisonTensorIso (V)) left left').choose
  exact { toFunctor := e.functor, linear := l, isEquivalence := e.isEquivalence_functor }

end CatLib.BalancedBifunctor.LeftSlices
