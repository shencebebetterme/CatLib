/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:01:47 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Classes
public import CatLib.TensorCategory.Grading.Clifford.StrongProduct

/-! # Clifford induction from the stabilizer of a module equivalence class -/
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


attribute [local instance] SubcategoryAction.left SubcategoryAction.submodule
open SubcategoryAction
set_option maxHeartbeats 1100000

attribute [local instance] SubcategoryAction.right

theorem sector_iff {I : Type*} [MulAction G I] {x y : I} :
    (γ.sector x y).obj X ↔ ∀ g : G, g • x ≠ y → (γ.π g).app X = 0 := by
  constructor
  · intro p g h
    obtain ⟨A,q,r,j,t⟩ := γ.splitting X g
    have z := (γ.sectors x).disjoint (in_sector q rfl) p h j
    rw [← t,z,comp_zero]
  · intro p
    obtain ⟨s,e⟩ := γ.total X
    apply (γ.sector x y).of_sum e
    intro g _
    by_cases h : g • x = y
    · obtain ⟨A,q,r,j,t⟩ := γ.splitting X g
      exact ⟨_,in_sector q h,r,j,t⟩
    · rw [p g h]
      exact (γ.sector x y).through_zero

namespace Strong
variable (s : γ.Strong) (g : G) (i : components γ M)
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]
variable (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]

    [∀ m : M, (actionRight C m).Additive]
    (hM : SimpleModule C M)

theorem base_simple :
    letI := s.classAction (M := M) k
    let A := (s.grading i k hM).part (point i)
    A.Nontrivial ∧ ∀ B : Topologizing M, B.Nontrivial → B.obj ≤ A.obj →
      (∀ ⦃X m⦄, (γ.sector (point i) (point i)).obj X → B.obj m → B.obj (X ⊙ₗ m)) →
        B = A := by
  let := s.classAction (M := M) k
  dsimp only
  rw [s.base_class i k hM]
  constructor
  · obtain ⟨m,p,z⟩ := i.property.2.1
    exact ⟨_,s.contains i.property _ m p,z⟩
  · intro B n le b
    exact s.irreducible i.property n (fun _ _ _ a p => b (in_sector p a)) le

variable [MonoidalPreadditive C]
include s in
/-- Theorem 1.5(2). The summand is the sum of the stabilizer translates
by `base_class`, simple by `base_simple`. The canonical balanced pairing
is graded by `sector_act` and is a module pairing by `GradedModule.slices`. -/
theorem clifford (Z : Type*) [Category* Z] [Preadditive Z] [Linear k Z] [HasFiniteBiproducts Z] :
    letI := s.classAction (M := M) k
    let W := s.grading i k hM
    (balancedRestriction Z (W.pair (point i)) (W.bilinear (point i) k)).IsEquivalence := by
  let := s.classAction (M := M) k
  let := s.class_transitive k hM
  exact s.product (s.grading i k hM) (point i) k Z

end Strong
end CatLib.TensorGrading
