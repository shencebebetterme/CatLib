/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:26:47 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Transitivity
public import CatLib.CategoryTheory.Abelian.Topologizing.Regroup
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Graded modules and the stabilizer summand -/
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

structure GradedModule (γ : TensorGrading G C) (I M : Type*) [MulAction G I]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] where
  part : I → Topologizing M
  decomposition : Topologizing.Decomposition part
  action : ∀ ⦃g i X m⦄, γ.grade g X → (part i).obj m → (part (g • i)).obj (X ⊙ₗ m)

variable {I : Type*} [MulAction G I]

namespace Strong
variable (s : γ.Strong) [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]
    [∀ m : M, (actionRight C m).Additive]
    (hM : SimpleModule C M) (a : γ.Minimal P)
    (q : components γ M → I)
    (e : ∀ g (i : components γ M), q ⟨s.translate g i.val,s.minimal i.property g⟩ = g • q i)

def gradedBy : GradedModule γ I M where
  part := (s.decomposition hM a).block q
  decomposition := (s.decomposition hM a).regroup q
  action {g i X m} u v := by
    apply (s.decomposition hM a).block_map q (actionLeft M X) v
    intro j w n p
    exact (s.decomposition hM a).present q ((e g j).trans (congrArg (g • ·) w)) _
      (s.moves j.property.1 u p)

include e in
theorem stabilizer_block :
    let i := q ⟨P,a⟩
    (s.gradedBy hM a q e).part i = s.induced a (MulAction.stabilizer G i) := by
  let i := q ⟨P,a⟩
  let H := MulAction.stabilizer G i
  apply Topologizing.ext
  suffices u : ((s.gradedBy hM a q e).part i).obj ≤ (s.induced a H).obj by
    suffices v : (s.induced a H).obj ≤ ((s.gradedBy hM a q e).part i).obj from
      fun m => ⟨u m,v m⟩
    apply Topologizing.join_le
    rintro ⟨_,g,p,rfl⟩
    exact (s.decomposition hM a).present q ((e g ⟨P,a⟩).trans p)
  apply (s.decomposition hM a).block_le q
  rintro ⟨Q,b⟩ h
  obtain ⟨g,rfl⟩ := s.transitive hM a b
  have p : g ∈ H := (e g ⟨P,a⟩).symm.trans h
  exact s.part a p

end Strong
end CatLib.TensorGrading
