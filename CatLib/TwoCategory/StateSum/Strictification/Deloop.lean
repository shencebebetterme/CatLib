/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.Basic
public import CatLib.TwoCategory.StateSum.Strictification.Duals
public import CatLib.TensorCategory.Pivotal.DualFamily
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
/-! # The semistrict 2-category of signed words -/

universe w v u

open CategoryTheory MonoidalCategory CatLib.TensorCategory

namespace DouglasReutter

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Deloop

variable {C}

section Linear

variable [Preadditive C]

instance : Preadditive (SignedWord C) where
  homGroup P Q := Equiv.addCommGroup
    { toFun := SignedWord.Hom.hom, invFun := fun f => ⟨f⟩ }
  add_comp P Q R f f' g := SignedWord.hom_ext (Preadditive.add_comp P.obj Q.obj R.obj _ _ _)
  comp_add P Q R f g g' := SignedWord.hom_ext (Preadditive.comp_add P.obj Q.obj R.obj _ _ _)

instance : (SignedWord.forget C).Additive where

variable {k : Type w} [Semiring k] [Linear k C]

instance : Linear k (SignedWord C) where
  homModule P Q := AddEquiv.module k
    { toFun := SignedWord.Hom.hom, invFun := fun f => ⟨f⟩, map_add' := fun _ _ => rfl }
  smul_comp P Q R r f g := SignedWord.hom_ext (Linear.smul_comp P.obj Q.obj R.obj r _ _)
  comp_smul P Q R f r g := SignedWord.hom_ext (Linear.comp_smul P.obj Q.obj R.obj _ r _)

instance : (SignedWord.forget C).Linear k where

end Linear

variable [BraidedCategory C]

variable {θ : 𝟭 C ≅ 𝟭 C}

variable (hθ : IsTwist θ)

end Deloop

end DouglasReutter
