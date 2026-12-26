/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TwoCategory.StateSum.Strictification.Words
public import CatLib.TensorCategory.RibbonDual
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

@[expose] public section
/-! # Duals of signed words -/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory CatLib.TensorCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace DouglasReutter.SignedWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable [BraidedCategory C]

noncomputable instance : BraidedCategory (SignedWord C) :=
  BraidedCategory.ofFullyFaithful (forget C)

noncomputable instance : (forget C).Braided where
  braided w w' := by
    have h : (forget C).map (β_ w w').hom =
        δ (forget C) w w' ≫ (β_ ((forget C).obj w) ((forget C).obj w')).hom ≫ μ (forget C) w' w :=
      (forget C).map_preimage _
    rw [h, Functor.Monoidal.μ_δ_assoc]

variable (θ : 𝟭 C ≅ 𝟭 C)

variable {θ}

variable (θ)

end DouglasReutter.SignedWord
