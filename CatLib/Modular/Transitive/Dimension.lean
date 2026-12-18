/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:29:22 +08:00
-/
module

public import CatLib.Modular.Transitive.Sine
public import CatLib.Modular.Transitive.SineWeight

/-! # The global dimension and squared dimensions at prime level -/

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

theorem trace_twice :
    ∑ i : L, S i i * t i ^ 2 = ribbonGaussSum r * ∑ i : L, (t i)⁻¹ := by
  let g := negativeGaussSum ℂ r
  have gp : ribbonGaussSum r * g = D := positive_mul_negativeGaussSum ℂ r h.modular
  have nz : g ≠ 0 := right_ne_zero_of_mul (gp.symm ▸ ribbonGlobalDimension_ne_zero_over ℂ r h.modular)
  apply mul_left_cancel₀ nz
  rw [← mul_assoc,mul_comm g (ribbonGaussSum r),gp]
  calc
    _ = ∑ i : L, ∑ j : L, (S i j * (t j)⁻¹) * S j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sMatrix_inverseTwist_sMatrix_over ℂ r h.modular]
      unfold g
      ring
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ∑ j : L, S i j * S j i = D := by
        change (S*S) i i = _
        rw [sMatrix_square_over ℂ r h.modular,h.self_dual,ite_eq_left rfl]
      rw [← e,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem global_sine (pr : Nat.Prime N) {ψ : AddChar (ZMod N) ℂ} {x : L → ZMod N}
    (labs : SquareLabels u x) (prim : IsPrimitiveRoot (ψ 1) N)
    (val : ∀ i, (t i)⁻¹ = ψ (x i - 1)) :
    -D * sine ψ 1 ^ 2 = (N:ℂ) := by
  let := Fact.mk pr
  rw [← gaussSum_mul_conj r h.modular]
  refine labs.weight prim (show ∀ i, S i i * sine ψ 1 = sine ψ (x i) from ?_) val h.trace_twice
  intro i
  simpa only [sine,mul_one] using h.sine_diagonal pr labs prim val i

theorem sine_row (pr : Nat.Prime N) {ψ : AddChar (ZMod N) ℂ} {x : L → ZMod N}
    (labs : SquareLabels u x) (prim : IsPrimitiveRoot (ψ 1) N)
    (val : ∀ i, (t i)⁻¹ = ψ (x i - 1))
    {c : ℂ} {k : ℕ} (root : c^3 = multiplicativeCentralCharge r) (phase : ψ 1 = (c^24)^k)
    (form : ∀ i, ((t i)^24)^k = t i) (i : L) (v : (ZMod N)ˣ) (e : x i = (v:ZMod N)^2) :
    (d i * sine ψ 1)^2 = sine ψ (v:ZMod N)^2 ∧
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ a, σ (sine ψ a) = sine ψ ((v:ZMod N)*a)) ∧
        ∀ j, S i j = σ (d j) * d i := by
  let := Fact.mk pr
  obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos r)
    (ZMod.val_coe_unit_coprime v).symm
  have power (a : ZMod N) : σ (ψ a) = ψ ((v:ZMod N)*a) := by
    have per : ψ a ^ N = 1 := by rw [← map_nsmul_eq_pow,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,map_zero_eq_one]
    rw [act _ per,← map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  obtain ⟨π,move,tw⟩ := squaredGaloisSymmetry r h.modular root σ
  have ij : π u = i := by
    have a := congrArg (fun y : ℂ => (y⁻¹^24)^k) (tw (fusionUnitClass ℂ))
    dsimp only at a
    rw [twistScalar_vacuum_over,one_div,← map_inv₀,← map_inv₀,inv_inv,
      ← map_pow,← map_pow,← map_pow,← map_pow,inv_div,div_pow,div_pow,form,← phase,
      power,power,mul_one,← sq,← e,div_eq_mul_inv,val,← map_add_eq_mul,add_sub_cancel] at a
    exact labs.inj (PrimeFourier.injective prim a.symm)
  have weight : σ D * d i ^ 2 = D := by
    have a := galois_normalized_weight r h.modular σ.toRingEquiv π move (fusionUnitClass ℂ)
    rw [ij,ribbonDimension_vacuum,one_pow,one_div,map_inv₀] at a
    have nz := ribbonGlobalDimension_ne_zero_over ℂ r h.modular
    rw [inv_eq_one_div,div_eq_div_iff ((map_ne_zero _).mpr nz) nz,one_mul] at a
    exact (mul_comm _ _).trans a.symm
  have g := h.global_sine pr labs prim val
  have z := congrArg σ g
  have sin : σ (sine ψ 1) = sine ψ (v:ZMod N) := by
    rw [sine,sine,map_sub,power,power,mul_one,mul_comm (v:ZMod N) 2,mul_neg,mul_comm (v:ZMod N) 2]
  rw [map_mul,map_neg,map_pow,sin,map_natCast,← g] at z
  refine ⟨?_,σ,fun a => ?_,fun j => ?_⟩
  · apply mul_left_cancel₀ (neg_ne_zero.mpr ((map_ne_zero σ).mpr
    (ribbonGlobalDimension_ne_zero_over ℂ r h.modular)))
    rw [mul_pow,← mul_assoc,neg_mul,weight,← z]
  · rw [sine,sine,map_sub,power,power,mul_neg,← mul_assoc,mul_comm (v:ZMod N) 2,mul_assoc]
  · have eq := move (fusionUnitClass ℂ) j
    rw [ribbonDimension_vacuum,sMatrix_vacuum_over,div_one,ij] at eq
    rw [eq,div_mul_cancel₀ _ (ribbonSimpleDimension_ne_zero r i)]

end Action

end CatLib.Transitive
