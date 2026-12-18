/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 10:07:02 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Trivializing
public import CatLib.TensorCategory.ExactSequence.Central.Free
public import CatLib.CategoryTheory.LinearAdjunction

/-! # Reconstruction of the tensor functor and its exact sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v
namespace TensorFunctor
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "K" => modules a
local notation "T" => rightModuleMonad (A)
local notation "J" => Monad.free (T)
variable [F.Additive] [F.Linear k]

omit [F.Monoidal] [F.Additive] in
include a in
theorem linearRight : R.Linear k := by
  apply (Functor.linear_iff k R).mpr
  intro X r
  apply (a.homEquiv (R.obj X) X).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit]
  erw [a.counit.naturality]
  simp

omit [F.Additive] in
theorem modulesLinear : (K).Linear k := by
  let := linearRight k a
  exact ⟨fun f r => Monad.Algebra.Hom.ext (R.map_smul r f)⟩

include a in
theorem connected : Module.finrank k (𝟙_ C ⟶ R.obj (𝟙_ D)) = 1 := by
  rw [(LinearAdjunction.homEquiv k a _ _).finrank_eq,
    (Linear.homCongr k (Functor.Monoidal.εIso F).symm (Iso.refl (𝟙_ D))).finrank_eq,
    ← End.linearEquiv.finrank_eq, ← (TensorCategory.unitEndEquiv (k := k) (C := D)).toLinearEquiv.finrank_eq,
    Module.finrank_self]

variable [R.Faithful] [PreservesFiniteColimits R]

/-- The comparison category carries the original central relative product. -/
@[instance_reducible] def moduleCategory : TensorCategory k (RightModules (A)) := by
  let := strong a
  let := modules_equivalence a
  let : (K).asEquivalence.functor.Monoidal := strong a
  let := (K).asEquivalence.inverseMonoidal
  let : RigidCategory (RightModules (A)) := rigidCategoryOfEquivalence (K).asEquivalence.symm.toAdjunction
  exact CentralMonObj.tensorOfConnected k (A) (connected k a)

omit [F.Additive] in
/-- Proposition 5.1, including the linear equivalence and the monoidal triangle. -/
theorem reconstruct :
    letI := strong a
    (K).IsEquivalence ∧ (K).Linear k ∧ (triangle a).hom.IsMonoidal :=
  ⟨modules_equivalence a,modulesLinear k a,triangle_monoidal a⟩

variable {B : Type*} [Category* B] {i : B ⥤ C}

/-- The algebra presentation keeps the given embedding of the kernel. -/
theorem free_sequence (s : TensorExactSequence i F) : TensorExactSequence i (J) := by
  let : TensorCategory k (RightModules (A)) := moduleCategory k a
  let : RigidCategory (RightModules (A)) := (moduleCategory k a).rigid
  let := CentralMonObj.monoidalPreadditive (A)
  have c := connected k a
  let := CentralMonObj.free_tensor k (A) c
  refine ⟨?_,CentralMonObj.free_dominant k (A) c,s.full,s.faithful,fun X =>
    (s.kernel X).trans (trivializes_iff k a X).symm⟩
  apply (IsNormalTensorFunctor.iff_right k (leftFromRight (T).adj).2 (T).adj).mpr
  exact (normal_iff_self k a).mp s.normal

end TensorFunctor
end CatLib
