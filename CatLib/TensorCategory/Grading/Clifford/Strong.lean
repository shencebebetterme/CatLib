/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:22:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Grading
public import CatLib.CategoryTheory.Abelian.Topologizing.Operations
public import CatLib.TensorCategory.Module.InvertibleAction
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Strong gradings of arbitrary abelian tensor categories -/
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

def Crossed (γ : TensorGrading G C) : Prop :=
  ∀ g : G, ∃ X, γ.grade g X ∧ IsTensorInvertible X

theorem inverse_grade (p : γ.grade g X) (t : IsTensorInvertible X) (e : X ⊗ Y ≅ 𝟙_ C) :
    γ.grade g⁻¹ Y := by
  have := t.isEquivalence_tensorLeft
  apply γ.detect
  intro h A q ne f
  have s : γ.grade 1 (X ⊗ Y) := (γ.grade 1).prop_of_iso e.symm γ.one
  have a : g * h ≠ 1 := fun w => ne (eq_inv_of_mul_eq_one_right w)
  apply (tensorLeft X).map_injective
  exact (γ.disjoint (γ.tensor p q) s a ((tensorLeft X).map f)).trans
    (γ.disjoint (γ.tensor p q) s a ((tensorLeft X).map 0)).symm

def Stable (γ : TensorGrading G C) (P : Topologizing M) : Prop :=
  ∀ ⦃X m⦄, γ.grade 1 X → P.obj m → P.obj (X ⊙ₗ m)

namespace Crossed
variable (s : γ.Crossed)

def line (g : G) : C := (s g).choose

theorem grade (g : G) : γ.grade g (s.line g) := (s g).choose_spec.1

theorem invertible (g : G) : IsTensorInvertible (s.line g) := (s g).choose_spec.2

instance translation (g : G) : (actionLeft M (s.line g)).IsEquivalence :=
  (s.invertible g).isEquivalence_actionLeft M

end Crossed

/-- One-sided factorizations of the unit in each degree. -/
def Strong (γ : TensorGrading G C) : Prop :=
  ∀ g : G, ∃ U V, γ.grade g U ∧ γ.grade g⁻¹ V ∧ Nonempty (U ⊗ V ≅ 𝟙_ C)

theorem Crossed.strong (s : γ.Crossed) : γ.Strong := by
  intro g
  obtain ⟨U,p,t⟩ := s g
  obtain ⟨V,⟨e⟩,_⟩ := (show IsTensorInvertible U from t)
  exact ⟨U,V,p,inverse_grade p t e,⟨e⟩⟩

namespace Strong
variable (s : γ.Strong)

def front (g : G) : C := (s g).choose
def back (g : G) : C := (s g).choose_spec.choose

theorem first (g : G) : γ.grade g (s.front g) := (s g).choose_spec.choose_spec.1
theorem second (g : G) : γ.grade g⁻¹ (s.back g) := (s g).choose_spec.choose_spec.2.1
def cancel (g : G) : s.front g ⊗ s.back g ≅ 𝟙_ C := (s g).choose_spec.choose_spec.2.2.some

variable [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]

def translate (g : G) (P : Topologizing M) : Topologizing M :=
  Topologizing.pull (actionLeft M (s.back g)) P

theorem test {P : Topologizing M} (t : γ.Stable P) (g : G) :
    (s.translate g P).obj m ↔ ∀ ⦃X⦄, γ.grade g⁻¹ X → P.obj (X ⊙ₗ m) := by
  constructor
  · intro h X p
    have q : γ.grade 1 (X ⊗ s.front g) := by
      simpa [TensorGrading.grade] using γ.tensor p (s.first g)
    let i : (X ⊗ s.front g) ⊙ₗ (s.back g ⊙ₗ m) ≅ X ⊙ₗ m :=
      αₗ X _ _ ≪≫ (actionLeft M X).mapIso
        ((αₗ _ _ m).symm ≪≫ (actionRight C m).mapIso (s.cancel g) ≪≫ λₗ[C] m)
    exact P.obj.prop_of_iso i (t q h)
  · intro h
    exact h (s.second g)

end Strong
end CatLib.TensorGrading
