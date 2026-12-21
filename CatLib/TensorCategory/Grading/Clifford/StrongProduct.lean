/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:55:33 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.ActionSection
public import CatLib.TensorCategory.Grading.Clifford.UnitFactor
public import CatLib.TensorCategory.Module.InductionSlices

/-! # Induction from a transitive grading using Definition 1.3 alone -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}


attribute [local instance] SubcategoryAction.left SubcategoryAction.right SubcategoryAction.submodule
open BalancedBifunctor.Free
variable [MonoidalPreadditive C] [∀ m : M, (actionRight C m).Additive]
    (s : γ.Strong) (W : GradedModule γ I M) (x : I)

variable (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]

def GradedModule.slices : (W.pair x).LeftSlices C :=
  SubcategoryAction.inductionSlices _ _ (SubcategoryAction.Stable.closed
    (D := (γ.sector x x).obj))

namespace Strong
variable [MulAction.IsPretransitive G I]

omit [MonoidalPreadditive C] in
theorem return_sector (y : I) :
    (γ.sector y x).obj (s.back (Crossed.rep G x y)) :=
  in_sector (s.second _) (inv_smul_eq_iff.mpr (Crossed.rep_smul x y).symm)

def splitting (y : I) :
    BalancedBifunctor.Splitting (W.pair x) (γ.sector x y).obj (W.part y).obj :=
  SubcategoryAction.splitting (D := (γ.sector x x).obj) (N := (W.part x).obj)
    (s.cancel (Crossed.rep G x y)) (fun p => sector_tensor (s.return_sector x y) p)
    (fun q => sector_act W (s.return_sector x y) q) (fun p q => sector_act W p q)

include s in
/-- Theorem 3.8(1). The action on the base component is a universal
balanced bilinear functor. Its left constraints are the action associators. -/
theorem product (D : Type*) [Category* D] [Preadditive D] [Linear k D] [HasFiniteBiproducts D] :
    (balancedRestriction D (W.pair x) (W.bilinear x k)).IsEquivalence := by
  let (A : (γ.sector x x).obj.FullSubcategory) :
      (MonoidalRightAction.actionRight C A).Additive :=
    inferInstanceAs (tensorRight A.obj).Additive
  have (y : I) : (s.splitting W x y).R.Additive := by
    unfold splitting SubcategoryAction.splitting
    dsimp only
    infer_instance
  have (y : I) : (s.splitting W x y).R.Linear k := by
    unfold splitting SubcategoryAction.splitting
    dsimp only
    infer_instance
  exact BalancedBifunctor.Splitting.universal (γ.sectors x) W.decomposition
    (s.splitting W x) (W.bilinear x k)

end Strong
end CatLib.TensorGrading
