/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Pivotal.Ribbon
public import Canon.Lemmas.TensorCat.EndScalar
public import Canon.Lemmas.TensorCat.SimpleClass
public import Canon.Lemmas.TensorCat.SimpleDual
public import Canon.TensorCat.Modular
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
/-! # The twist as a scalar -/

open CategoryTheory MonoidalCategory Module

universe w v u

namespace TensorCat

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The twist of an object whose endomorphism ring is `k` is the multiple of the identity by
its scalar. -/
theorem twistScalar_smul_id (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) :
    twistScalar k θ X • 𝟙 X = θ.hom.app X :=
  endScalar_smul_id_eq hX (θ.hom.app X)

/-- The scalar of the twist is the same on isomorphic objects. -/
theorem twistScalar_eq_of_iso (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    twistScalar k θ X = twistScalar k θ Y :=
  endScalar_app_eq_of_iso k θ.hom e

variable [MonoidalCategory C]

variable [RightRigidCategory C] [MonoidalPreadditive C]

/-- The dual morphism of a scalar multiple of the identity of `X` is the same multiple of the
identity of the dual of `X`. -/
theorem rightAdjointMate_smul_id [MonoidalLinear k C] (a : k) (X : C) :
    rightAdjointMate (a • 𝟙 X) = a • 𝟙 (Xᘁ : C) := by
  rw [← rightAdjointMate_id]
  simp [rightAdjointMate]

variable [BraidedCategory C]

end Scalar

section Classes

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

variable [IsAlgClosed k] [RightRigidCategory C]

end Classes

end TensorCat
