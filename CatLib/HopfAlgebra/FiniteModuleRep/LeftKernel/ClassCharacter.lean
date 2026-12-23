/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:21:00 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Pieces
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.TraceLabel

/-! # Characters indexed by minimal normal left coideals -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open CategoryTheory Coalgebra FiniteModuleRep HopfAlgebra IntegralPairing QuantumDouble MonoidalCategory FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep ℂ H))]
local notation "C" => FiniteModuleRep ℂ H
local instance : RigidCategory (C) := rigidCategory (finite_antipode_bijective ℂ H)
local instance : FusionCategory ℂ (C) := semisimpleFusion ℂ H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep ℂ H) ℂ
local notation "D" => Center (C)
attribute [local instance] FusionCenter.centerRigid
local instance : FusionCategory ℂ (D) := FusionCategory.center ℂ (C)
local notation "F" => QuantumDouble.fiber ℂ H
local notation "I" => SimpleClass (D)
local notation "R" => GrothendieckRing (C)

open HigherIndicator
omit [Fintype (SimpleClass (FiniteModuleRep ℂ H))] in
theorem adjoint_trace (X : C) (a x : H) :
    LinearMap.trace ℂ _ (X.ρ (adjointAverage (ℛ ℂ a) x)) =
      counit («R» := ℂ) a * LinearMap.trace ℂ _ (X.ρ x) := by
  have inv (y : H) : antipode ℂ (antipode ℂ y) = y :=
    DFunLike.congr_fun (antipode_sq_eq_one ℂ H) y
  have e := congrArg (antipode ℂ) (sum_antipode_mul_eq_algebraMap_counit (ℛ ℂ a))
  simp only [map_sum,antipode_mul_antidistrib,inv,Algebra.algebraMap_eq_smul_one,map_smul,
    antipode_one] at e
  have step (b c : H) : LinearMap.trace ℂ _ (X.ρ (b * (x*c))) =
      LinearMap.trace ℂ _ (X.ρ (x * (c*b))) := by
    rw [map_mul,LinearMap.trace_mul_comm,← map_mul,mul_assoc]
  simp only [adjointAverage,map_sum,step]
  rw [← map_sum,← map_sum,← Finset.mul_sum,e,mul_smul_comm,mul_one,map_smul,map_smul,smul_eq_mul]

def classTrace (i : I) (X : C) : i.rep.1 ⟶ 𝟙_ (C) where
  hom := ModuleCat.ofHom (LinearMap.trace ℂ _ ∘ₗ X.ρ.toLinearMap ∘ₗ classMap (functional i))
  comm a z := by
    change LinearMap.trace ℂ _ (X.ρ (classMap (functional i) (i.rep.1.ρ a z))) =
      counit («R» := ℂ) a * LinearMap.trace ℂ _ (X.ρ (classMap (functional i) z))
    rw [classMap_action,adjoint_trace]

theorem Minimal.label (comm : IsMulCommutative (R)) {V : Submodule ℂ H} (h : Minimal V) :
    ∃ μ : K →+* ℂ, HopfImage.Labels V μ := by
  obtain ⟨i,rfl⟩ := h.eq_piece comm
  obtain ⟨v,hv,e⟩ := h.1.stable.exists_normalized h.2.1
  apply HopfImage.trace_label h.1.stable hv e
  obtain ⟨w,rfl⟩ := hv
  have np : functional i ≠ 0 := by
    rw [classMap_counit] at e
    intro n
    rw [n] at e
    exact zero_ne_one (α := ℂ) e
  rintro X _ ⟨z,rfl⟩
  obtain ⟨c,hc⟩ := multiplicity_one comm i np (classTrace i X)
  have t (y : i.rep.1.V) :
      LinearMap.trace ℂ _ (X.ρ (classMap (functional i) y)) =
        c * counit («R» := ℂ) (classMap (functional i) y) := by
    rw [classMap_counit]
    exact congrArg (fun f : i.rep.1 ⟶ 𝟙_ (C) => f.hom.hom y) hc.symm
  rw [t,t,e,mul_one,mul_comm]

end CatLib.LeftCoideal
