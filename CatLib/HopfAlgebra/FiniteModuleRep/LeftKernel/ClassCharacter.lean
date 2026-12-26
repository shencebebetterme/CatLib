/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:21:00 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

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

universe u
variable {𝕜 H : Type u} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Ring H] [HopfAlgebra 𝕜 H] [FiniteDimensional 𝕜 H]
    [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))]
local notation "C" => FiniteModuleRep 𝕜 H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance classCharacterFusion : FusionCategory 𝕜 (C) := semisimpleFusion 𝕜 H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep 𝕜 H) 𝕜
local notation "D" => Center (C)
attribute [local instance] FusionCenter.centerRigid
local instance classCharacterCenter : FusionCategory 𝕜 (D) := FusionCategory.center 𝕜 (C)
local notation "F" => QuantumDouble.fiber 𝕜 H
local notation "I" => SimpleClass (D)
local notation "R" => GrothendieckRing (C)

open HigherIndicator
omit [IsAlgClosed 𝕜] [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))] in
theorem adjoint_trace (X : C) (a x : H) :
    LinearMap.trace 𝕜 _ (X.ρ (adjointAverage (ℛ 𝕜 a) x)) =
      counit («R» := 𝕜) a * LinearMap.trace 𝕜 _ (X.ρ x) := by
  have inv (y : H) : antipode 𝕜 (antipode 𝕜 y) = y :=
    DFunLike.congr_fun (antipode_sq_eq_one 𝕜 H) y
  have e := congrArg (antipode 𝕜) (sum_antipode_mul_eq_algebraMap_counit (ℛ 𝕜 a))
  simp only [map_sum,antipode_mul_antidistrib,inv,Algebra.algebraMap_eq_smul_one,map_smul,
    antipode_one] at e
  have step (b c : H) : LinearMap.trace 𝕜 _ (X.ρ (b * (x*c))) =
      LinearMap.trace 𝕜 _ (X.ρ (x * (c*b))) := by
    rw [map_mul,LinearMap.trace_mul_comm,← map_mul,mul_assoc]
  simp only [adjointAverage,map_sum,step]
  rw [← map_sum,← map_sum,← Finset.mul_sum,e,mul_smul_comm,mul_one,map_smul,map_smul,smul_eq_mul]

def classTrace (i : I) (X : C) : i.rep.1 ⟶ 𝟙_ (C) where
  hom := ModuleCat.ofHom (LinearMap.trace 𝕜 _ ∘ₗ X.ρ.toLinearMap ∘ₗ classMap (functional i))
  comm a z := by
    change LinearMap.trace 𝕜 _ (X.ρ (classMap (functional i) (i.rep.1.ρ a z))) =
      counit («R» := 𝕜) a * LinearMap.trace 𝕜 _ (X.ρ (classMap (functional i) z))
    rw [classMap_action,adjoint_trace]

theorem Minimal.label (comm : IsMulCommutative (R)) {V : Submodule 𝕜 H} (h : Minimal V) :
    ∃ μ : K →+* 𝕜, HopfImage.Labels V μ := by
  obtain ⟨i,rfl⟩ := h.eq_piece comm
  obtain ⟨v,hv,e⟩ := h.1.stable.exists_normalized h.2.1
  apply HopfImage.trace_label h.1.stable hv e
  obtain ⟨w,rfl⟩ := hv
  have np : functional i ≠ 0 := by
    rw [classMap_counit] at e
    intro n
    rw [n] at e
    exact zero_ne_one (α := 𝕜) e
  rintro X _ ⟨z,rfl⟩
  obtain ⟨c,hc⟩ := multiplicity_one comm i np (classTrace i X)
  have t (y : i.rep.1.V) :
      LinearMap.trace 𝕜 _ (X.ρ (classMap (functional i) y)) =
        c * counit («R» := 𝕜) (classMap (functional i) y) := by
    rw [classMap_counit]
    exact congrArg (fun f : i.rep.1 ⟶ 𝟙_ (C) => f.hom.hom y) hc.symm
  rw [t,t,e,mul_one,mul_comm]

end CatLib.LeftCoideal
