/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:32:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.FusionCategory.Sphericalization.CanonicalFusion
public import CatLib.TensorCategory.Equivariantization.Rank

/-! # Rank and FP dimension under canonical sphericalization -/

@[expose] public section
noncomputable section
universe u
namespace CatLib.FusionCenter.CanonicalCover
open CategoryTheory SphericalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] fusion CategoricalGroupAction.trivial tensorAction

variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [FusionCategory k C] [NeZero (2 : k)]

local instance : NeZero (Fintype.card CoverGroup.{u} : k) :=
  ⟨by rw [show Fintype.card CoverGroup.{u} = 2 by decide, Nat.cast_ofNat]; exact NeZero.ne _⟩

/-- The rank of the canonical spherical cover is at most twice the base rank. -/
theorem rank_le :
    Nat.card (SimpleClass (Cover k C)) ≤ 2 * Nat.card (SimpleClass C) := by
  let e := equivariantizationEquivalence k C
  rw [Nat.card_congr (SimpleClass.equivOfEquivalence e)]
  simpa only [show Fintype.card CoverGroup.{u} = 2 by decide] using
    EquivariantObject.rank_le k CoverGroup.{u} C

/-- Sphericalization doubles the global FP dimension. -/
theorem globalFPDim_twice :
    fusionGlobalFPDim (C := Cover k C) k = 2 * fusionGlobalFPDim (C := C) k := by
  let e := equivariantizationEquivalence k C
  let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let : e.functor.Monoidal := equivariantizationMonoidal k C
  let : e.functor.Linear k := equivariantizationLinear k C
  rw [fusionGlobalFPDim_equivalence k e, EquivariantObject.globalFPDim,
    show Fintype.card CoverGroup.{u} = 2 by decide, Nat.cast_ofNat]

end CatLib.FusionCenter.CanonicalCover
