/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:43:43 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Induction

/-! # Induction along a transitive grading as a balanced tensor product -/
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
    (s : γ.Crossed) (W : GradedModule γ I M) (x : I)

variable (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]

namespace GradedModule
omit [∀ X : C, (actionLeft M X).Additive] in
theorem first_map (n : (W.part x).obj.FullSubcategory) (f : X ⟶ Y) :
    ((W.pair x).first n).map f = (actionRight C n.obj).map f :=
  actionHom_id f n.obj

omit [∀ X : C, (actionLeft M X).Additive] in
theorem second_map (X : C) {n p : (W.part x).obj.FullSubcategory} (f : n ⟶ p) :
    ((W.pair x).second X).map f = (actionLeft M X).map f.hom :=
  id_actionHom X f.hom

theorem bilinear : bilinearBalanced k (W.pair x) := by
  constructor
  · intro n
    exact ⟨⟨by intros; simp only [first_map,Functor.map_add]⟩,
      ⟨by intros; simp only [first_map,Functor.map_smul]⟩⟩
  · intro X
    exact ⟨⟨by intros; simp only [second_map]; exact (actionLeft M X).map_add⟩,
      ⟨by intros; simp only [second_map]; exact (actionLeft M X).map_smul _ _⟩⟩
end GradedModule

include s in
/-- Galindo, Theorem 3.8(1). The target of the universal property can be any
linear category with finite direct sums. -/
theorem Crossed.product [MulAction.IsPretransitive G I]
    (D : Type*) [Category* D] [Preadditive D] [Linear k D] [HasFiniteBiproducts D] :
    (balancedRestriction D (W.pair x) (W.bilinear x k)).IsEquivalence := by
  let (A : (γ.sector x x).obj.FullSubcategory) :
      (MonoidalRightAction.actionRight C A).Additive :=
    inferInstanceAs (tensorRight A.obj).Additive
  exact universal _ _ (s.free_tensor x) (s.free_action W x)

end CatLib.TensorGrading
