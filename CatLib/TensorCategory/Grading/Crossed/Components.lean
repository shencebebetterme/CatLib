/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:42:27 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.TranslatePair
public import CatLib.TensorCategory.Module.RegularTranslation
public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Crossed linear gradings and their regular charts -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-- A grading with the base field recorded for the comparison of linear functors. -/
structure LinearGrading (k C G : Type*) [Field k] [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [Group G] where
  grading : TensorGrading G C

namespace LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type*} [Group G] (γ : LinearGrading k C G)
set_option maxHeartbeats 1200000


abbrev component := γ.grading.grade
abbrev Component (g : G) := (γ.component g).FullSubcategory

def IsStrong : Prop := γ.grading.Crossed

theorem IsStrong.invertible {γ : LinearGrading k C G} (s : γ.IsStrong) (g : G) :
    ∃ X, γ.component g X ∧ IsTensorInvertible X := s g

theorem tensor_support {g h : G} {X Y : C} (p : γ.component g X) (q : γ.component h Y) :
    γ.component (g*h) (X ⊗ Y) := γ.grading.tensor p q

theorem factor_of_invertible {g h : G} {X Z : C} (p : γ.component g X)
    (t : IsTensorInvertible X) (q : γ.component (g*h) Z) :
    ∃ Y : γ.Component h, Nonempty (Z ≅ X ⊗ Y.obj) := by
  obtain ⟨V,⟨a⟩,_⟩ := (show IsTensorInvertible X from t)
  have v := TensorGrading.inverse_grade (γ := γ.grading) p t a
  have y : γ.component h (V ⊗ Z) := by
    simpa only [inv_mul_cancel_left] using γ.tensor_support v q
  exact ⟨⟨_,y⟩,⟨(λ_ Z).symm ≪≫ whiskerRightIso a.symm Z ≪≫ α_ X V Z⟩⟩

theorem neutral_invertible (A : γ.Component 1) (h : IsTensorInvertible A.obj) :
    IsTensorInvertible A := by
  obtain ⟨V,⟨a⟩,⟨b⟩⟩ := (show IsTensorInvertible A.obj from h)
  have v := TensorGrading.inverse_grade (γ := γ.grading) A.property h a
  rw [inv_one] at v
  exact ⟨⟨V,v⟩,⟨(γ.component 1).isoMk a⟩,⟨(γ.component 1).isoMk b⟩⟩

open MonoidalLeftAction
local notation "D" => γ.Component 1
variable {g : G}

def regularComponent (X : γ.Component g) (h : IsTensorInvertible X.obj) :
    ModuleEquivalence (D) (D) (γ.Component g) := by
  let F := actionRight (D) X
  let := h.isEquivalence_tensorRight
  refine { toModuleFunctor := actionRightModuleFunctor X
           isEquivalence := (show F.IsEquivalence from ?_) }
  refine { full := ⟨?_⟩, faithful := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro m p f f' eq
    exact (γ.component 1).hom_ext ((tensorRight X.obj).map_injective
      (show (tensorRight X.obj).map f.hom = (tensorRight X.obj).map f'.hom from
        congrArg (γ.component g).ι.map eq))
  · intro m p f
    let a := (tensorRight X.obj).preimage (X := m.obj) (Y := p.obj) f.hom
    exact ⟨(γ.component 1).homMk a,
      (γ.component g).hom_ext ((tensorRight X.obj).map_preimage f.hom)⟩
  · intro Z
    obtain ⟨V,⟨a⟩,⟨b⟩⟩ := (show IsTensorInvertible X.obj from h)
    have v := TensorGrading.inverse_grade (γ := γ.grading) X.property h a
    have y : γ.component 1 (Z.obj ⊗ V) := by
      simpa only [mul_inv_cancel] using γ.tensor_support Z.property v
    exact ⟨⟨_,y⟩,⟨(γ.component g).isoMk
      (α_ Z.obj V X.obj ≪≫ whiskerLeftIso Z.obj b ≪≫ ρ_ Z.obj)⟩⟩

end LinearGrading
end CatLib
