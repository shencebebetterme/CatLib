/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:26:17 +08:00
-/
module

public import CatLib.Modular.Transitive.Frequencies

/-! # The diagonal Hopf links of a transitive prime-level category -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open AddChar
open Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
local notation "ρ₀" => ProjGenLinGroup.mk
namespace Action
variable (h : Action r)
include h

theorem split_trace (pr : Nat.Prime N) (a : ZMod N)
    (sp : ∃ v : (ZMod N)ˣ, v^2 ≠ 1 ∧ a = (v:ZMod N)+(↑v⁻¹:ZMod N)) :
    ∑ j : L, S j j * ((t j)⁻¹)^a.val = 0 := by
  let := Fact.mk pr
  obtain ⟨ρ,hs,ht⟩ := exists_ribbon_projective_congruence r h.modular
  have zero (v : (ZMod N)ˣ) (ne : v^2 ≠ 1) :
      ∃ Y : GL L ℂ, ρ (CongruenceProjection.diagonal v) = ρ₀ Y ∧ Y.val.trace = 0 := by
    obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos r)
      (ZMod.val_coe_unit_coprime v).symm
    obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r h.modular σ.toRingEquiv
    have ha : ((v:ZMod N).val:ZMod N) = (v:ZMod N) := ZMod.natCast_zmod_val _
    obtain ⟨Y,ε,hy,_,ev⟩ := h.galois_diagonal ρ hs ht σ π move v ha act
    refine ⟨Y,hy,Finset.sum_eq_zero fun i _ => ?_⟩
    have fixed : π i ≠ i := fun e => ne ((h.fiber_iff σ π move v ha act i).mp (by rw [e]))
    have eq := ev (Pi.single i 1) i
    change (Y.val *ᵥ Pi.single i 1) i = _ at eq
    simpa [Matrix.mulVec_single,fixed] using eq
  have eq := TranslationSpectrum.trace_zero ρ hs ht a sp zero
  rw [Units.val_mul,Units.val_pow_eq_pow_val] at eq
  change (S * Matrix.diagonal (fun i => (t i)⁻¹) ^ a.val).trace = 0 at eq
  simpa only [Matrix.trace,diag_apply,diagonal_pow,mul_diagonal,Pi.pow_apply] using eq

theorem sine_diagonal (pr : Nat.Prime N) {ψ : AddChar (ZMod N) ℂ} {x : L → ZMod N}
    (labs : SquareLabels u x) (prim : IsPrimitiveRoot (ψ 1) N)
    (val : ∀ i, (t i)⁻¹ = ψ (x i - 1)) (i : L) :
    S i i * (ψ 2 - ψ (-2)) = ψ (2*x i) - ψ (-(2*x i)) := by
  let := Fact.mk pr
  apply labs.diagonal prim (fun j => S j j) (by
    rw [sMatrix_vacuum_over,ribbonDimension_vacuum_over]) _ i
  intro j ne
  let a := SquareLabels.splitValue x j
  have tr := h.split_trace pr a (labs.split ne)
  rw [← mul_zero (ψ a),← tr,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [val,← map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm (S k k),
    ← mul_assoc,← map_add_eq_mul,show a + a*(x k-1) = a*x k by ring]

end Action

end CatLib.Transitive
