/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:01:11 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Transport

/-! # Clifford theory on neutral module equivalence classes -/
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

instance component_stable (i : components γ M) :
    SubcategoryAction.Stable (γ.grade 1) i.val.obj :=
  ⟨fun X _ => i.property.1 X.property⟩

section
variable (γ) (M : Type*) [Category* M] [Abelian M] [MonoidalLeftAction C M]

def relation : Setoid (components γ M) where
  r i j := Nonempty (ModuleEquivalence (γ.grade 1).FullSubcategory
    i.val.obj.FullSubcategory j.val.obj.FullSubcategory)
  iseqv := ⟨fun _ => ⟨ModuleEquivalence.refl _ _⟩,fun ⟨e⟩ => ⟨e.inverse⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Omega := Quotient (γ.relation M)
end

abbrev point (i : components γ M) : γ.Omega M := Quotient.mk _ i

theorem point_eq (i j : components γ M) :
    point i = point j ↔ Nonempty (ModuleEquivalence (γ.grade 1).FullSubcategory
      i.val.obj.FullSubcategory j.val.obj.FullSubcategory) := Quotient.eq

namespace Strong
variable (s : γ.Strong) (g : G) (i : components γ M)
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]
variable (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]
def go : components γ M := ⟨s.translate g i.val,s.minimal i.property g⟩

def onClasses : γ.Omega M → γ.Omega M :=
  Quotient.lift (fun i => point (s.go g i)) (by
    rintro i j ⟨e⟩
    exact (point_eq _ _).mpr ⟨s.compare g ⟨i.val,i.property.1⟩ k ⟨j.val,j.property.1⟩ e⟩)

@[instance_reducible] def classAction : MulAction G (γ.Omega M) where
  smul g := s.onClasses (M := M) g k
  one_smul := Quotient.ind fun i => congrArg point
    (show s.go 1 i = i from Subtype.ext (s.one i.property.1))
  mul_smul g h := Quotient.ind fun i => congrArg point
    (show s.go (g*h) i = s.go g (s.go h i) from Subtype.ext (s.mul i.property.1 g h).symm)

theorem on_point :
    letI := s.classAction (M := M) k
    g • point i = point (s.go g i) := rfl

variable [∀ m : M, (actionRight C m).Additive] (hM : SimpleModule C M)

include hM in
theorem class_transitive :
    letI := s.classAction (M := M) k
    MulAction.IsPretransitive G (γ.Omega M) := by
  let := s.classAction (M := M) k
  constructor
  refine Quotient.ind₂ ?_
  intro i j
  obtain ⟨g,e⟩ := s.transitive hM i.property j.property
  exact ⟨g,congrArg point (show s.go g i = j from Subtype.ext e)⟩

def stabilizer : Subgroup G :=
  letI := s.classAction (M := M) k
  MulAction.stabilizer G (point i)

omit [∀ m : M, (actionRight C m).Additive] in
theorem stabilizer_iff :
    g ∈ s.stabilizer i k ↔ Nonempty (ModuleEquivalence (γ.grade 1).FullSubcategory
      (s.go g i).val.obj.FullSubcategory i.val.obj.FullSubcategory) :=
  point_eq _ _

def grading :
    letI := s.classAction (M := M) k
    GradedModule γ (γ.Omega M) M :=
  letI := s.classAction (M := M) k
  s.gradedBy hM i.property point (fun _ _ => rfl)

theorem base_class :
    letI := s.classAction (M := M) k
    (s.grading i k hM).part (point i) = s.induced i.property (s.stabilizer i k) := by
  let := s.classAction (M := M) k
  exact s.stabilizer_block hM i.property point (fun _ _ => rfl)

end Strong
end CatLib.TensorGrading
