/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:50:06 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Coideal
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Quotient

/-! # Recovering left kernels from augmentation ideals -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory Coalgebra FiniteModuleRep LeftCoideal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance coinvariantFusion : FusionCategory k (C) := semisimpleFusion k H
variable (X Y : FiniteModuleRep k H)
local notation "S" => generated k X
local notation "Q" => quotient k (S)

theorem quotient_leg (a : H) :
    a ∈ leftKernel X ↔ ∀ f : Module.Dual k H, (Q) (leg f a) = algebraMap k _ (f a) := by
  refine ⟨fun h f => ?_,fun h => leftKernel.leg_iff.mpr fun f x => ?_⟩
  · rw [quotient_scalar k X (leftKernel.coideal h f),leg_counit]
  · let Z : (S).Category := ⟨X,mem k X⟩
    have w := quotient_apply k (S) (leg f a) Z
    rw [h,Algebra.algebraMap_eq_smul_one] at w
    exact DFunLike.congr_fun w.symm x

/-- Right coinvariants of H → H//L recover L. -/
theorem leftKernel_iff (a : H) :
    a ∈ leftKernel X ↔ TensorProduct.map LinearMap.id (Q).toLinearMap
      (comul (R := k) a) = a ⊗ₜ[k] 1 := by
  rw [quotient_leg]
  constructor
  · intro h
    apply slice_ext
    intro f
    rw [slice_map,slice_tmul,← Algebra.algebraMap_eq_smul_one]
    exact h f
  intro h f
  rw [Algebra.algebraMap_eq_smul_one]
  change (Q).toLinearMap (slice f (comul a)) = _
  rw [← slice_map,h,slice_tmul]

/-- Proposition 5.2(2) for the kernels of arbitrary representations. -/
theorem leftKernel_le_iff :
    leftKernel X ≤ leftKernel Y ↔
      ∀ a, (Q) a = 0 → quotient k (generated k Y) a = 0 := by
  constructor
  · intro h a t
    obtain ⟨x,b,hb,z,e⟩ := (quotient_augmentation k X a).mp t
    exact (quotient_augmentation k Y a).mpr ⟨x,b,h hb,z,e⟩
  intro h a t
  apply (quotient_leg k Y _).mpr
  intro f
  rw [← AlgHomClass.commutes (quotient k (generated k Y)),← sub_eq_zero,← map_sub]
  apply h
  rw [map_sub,AlgHomClass.commutes,(quotient_leg k X a).mp t,sub_self]

end CatLib.HopfImage
