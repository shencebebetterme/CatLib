/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:25:12 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Orbit

/-! # Transitivity on actual simple abelian submodules -/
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

namespace Strong
variable (s : γ.Strong) [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]

@[instance_reducible] def permutation (M : Type*) [Category* M] [Abelian M]
    [MonoidalLeftAction C M] [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms] : MulAction G (components γ M) where
  smul g i := ⟨s.translate g i.val,s.minimal i.property g⟩
  one_smul i := Subtype.ext (s.one i.property.1)
  mul_smul g h i := Subtype.ext (s.mul i.property.1 g h).symm

variable [∀ m : M, (actionRight C m).Additive]
    (hM : SimpleModule C M)
include hM

theorem cover (t : γ.Minimal P) (m : M) : (s.induced t ⊤).obj m := by
  apply hM
  · obtain ⟨x,p,n⟩ := t.2.1
    exact ⟨x,s.contains t ⊤ x p,n⟩
  · exact homogeneous (γ := γ) (fun _ _ _ q => s.graded t (Subgroup.mem_top _) q)

theorem transitive (a : γ.Minimal P) (b : γ.Minimal Q) :
    ∃ g, s.translate g P = Q := by
  obtain ⟨x,p,z⟩ := b.2.1
  obtain ⟨⟨_,i,_,rfl⟩,y,q,w,n⟩ := Topologizing.exists_overlap
    (P := fun j : s.orbit P ⊤ => j.val) Q (s.cover hM a x) p z
  exact ⟨i,(s.minimal a i).eq b w q n⟩

theorem pretransitive :
    letI := s.permutation M
    MulAction.IsPretransitive G (components γ M) := by
  let := s.permutation M
  constructor
  intro i j
  obtain ⟨g,e⟩ := s.transitive hM i.property j.property
  exact ⟨g,Subtype.ext e⟩

include s in
theorem decomposition (a : γ.Minimal P) :
    Topologizing.Decomposition (fun i : components γ M => i.val) where
  separated := separated {Q | γ.Minimal Q} fun _ e => e
  total m := by
    let D := separated (γ := γ) {Q : Topologizing M | γ.Minimal Q} fun _ e => e
    let S := Topologizing.join (fun i : components γ M => i.val) D
    refine Topologizing.join_le (separated _ (s.orbit_minimal a ⊤)) S ?_ m (s.cover hM a m)
    intro i x h
    exact Topologizing.Span.single (P := fun i : components γ M => i.val)
      ⟨_,s.orbit_minimal a ⊤ _ i.property⟩ h

end Strong
end CatLib.TensorGrading
