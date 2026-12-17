/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:31:13 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Equivariantization
public import CatLib.FusionCategory.Equivalence
public import CatLib.TensorCategory.Equivariantization.Fusion

/-! # The fusion structure on canonical sphericalization away from characteristic two -/

@[expose] public section
noncomputable section
universe u
namespace CatLib
open CategoryTheory MonoidalCategory Limits SphericalCover
set_option backward.isDefEq.respectTransparency false

/-- Replace the chosen duals of a fusion category without changing its underlying
abelian category, scalar action, tensor product or any finiteness data. -/
@[instance_reducible] def FusionCategory.withRigid (k : Type u) [Field k] (C : Type*) [Category* C]
    [s : FusionCategory k C] (r : RigidCategory C) : FusionCategory k C := by
  let h := s.toIsMultifusionCategory
  letI := r
  letI : IsMultitensorCategory k C := {
    toLocallyFinite := h.toLocallyFinite
    toMonoidalLinear := h.toMonoidalLinear }
  letI : IsFusionCategory k C := {
    toFiniteAbelianCategory := s.toFiniteAbelianCategory
    semisimple := h.semisimple
    unit_scalars := s.toIsTensorCategory.unit_scalars }
  exact FusionCategory.ofExisting k C

namespace FusionCenter.CanonicalCover
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
    [NeZero (2 : k)]
attribute [local instance] CategoricalGroupAction.trivial

private theorem coverCard : Fintype.card CoverGroup.{u} = 2 := by decide

/-- In characteristic different from two, the canonical cover is fusion with
its original tensor product and its explicitly constructed rigid duals. -/
@[instance_reducible] def fusion : FusionCategory k (Cover k C) := by
  letI : NeZero (Fintype.card CoverGroup.{u} : k) := ⟨by rw [coverCard]; exact_mod_cast (NeZero.ne (2 : k))⟩
  letI := tensorAction k C
  letI := monoidal (C := C) k
  letI := preadditive k C
  letI := linear k C
  let e := equivariantizationEquivalence k C
  letI := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  letI : e.functor.Linear k := equivariantizationLinear k C
  letI : e.functor.Monoidal := equivariantizationMonoidal k C
  letI := FusionCategory.ofMonoidalEquivalence k e
  exact FusionCategory.withRigid k (Cover k C) (rigid (C := C) k)

attribute [local instance] fusion
local notation "F" => SphericalCover.forget (canonicalFourthDual (C := C) k)

/-- Forgetting a normalized lift is strong monoidal with identity structural maps on carriers. -/
@[instance_reducible] def forgetMonoidal : (F).Monoidal :=
  SphericalCover.forgetMonoidal (canonicalFourthDual_tensor k) ⟨doubleDualUnit, (canonicalFourthDual_unit k).symm⟩ rfl

instance forgetAdditive : (F).Additive := by
  let e := equivariantizationEquivalence k C
  let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  exact Functor.additive_of_iso (equivariantizationForgetIso k C)

instance forgetLinear : (F).Linear k := by
  let := tensorAction k C
  let := equivariantizationLinear k C
  exact Functor.linear_of_iso (R := k) (equivariantizationForgetIso k C)

instance forgetPreservesMonomorphisms : (F).PreservesMonomorphisms := by
  let e := equivariantizationEquivalence k C
  exact Functor.PreservesMonomorphisms.of_iso (equivariantizationForgetIso k C)

end FusionCenter.CanonicalCover
end CatLib
