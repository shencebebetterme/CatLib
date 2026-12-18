/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:25:44 +08:00
-/
module

public import CatLib.Modular.Transitive.Irreducible
public import CatLib.Modular.Transitive.SquareLabels
public import CatLib.Modular.Transitive.Trace

/-! # Square frequencies of a prime-level transitive category -/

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

theorem frequencies (pr : Nat.Prime N) :
    ∃ (ψ : AddChar (ZMod N) ℂ) (x : L → ZMod N), SquareLabels u x ∧
      IsPrimitiveRoot (ψ 1) N ∧ (∀ i, (t i)⁻¹ = ψ (x i - 1)) ∧
      ∃ (c : ℂ) (k : ℕ), c^3 = multiplicativeCentralCharge r ∧ ψ 1 = (c^24)^k ∧
        ∀ i, ((t i)^24)^k = t i := by
  let := Fact.mk pr
  obtain ⟨_,cop⟩ := h.large_prime pr (dvd_refl _)
  let b := (ZMod.unitOfCoprime 24 cop.symm)⁻¹
  let k := (b:ZMod N).val
  have inv : 24*k ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    unfold k
    rw [ZMod.natCast_zmod_val]
    exact (ZMod.unitOfCoprime 24 cop.symm).mul_inv
  obtain ⟨c,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3:ℕ))
  let z := (c^24)^k
  have prim : IsPrimitiveRoot z N :=
    (show IsPrimitiveRoot (c^24) N from h.charge_period root ▸ IsPrimitiveRoot.orderOf _).pow_of_coprime
      k (ZMod.val_coe_unit_coprime b)
  let ψ := zmodChar N prim.pow_eq_one
  have unit : ψ 1 = z := by simpa only [Nat.cast_one,pow_one] using zmodChar_apply' prim.pow_eq_one 1
  have pn : IsPrimitiveRoot (ψ 1) N := unit.symm ▸ prim
  have inj := PrimeFourier.injective pn
  have form (i : L) : ((t i)^24)^k = t i := by
    rw [← pow_mul,pow_eq_pow_of_modEq inv ((ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _) i),
      pow_one]
  have eval (σ : ℂ ≃ₐ[ℚ] ℂ) (a : ℕ) (power : ∀ y : ℂ, y^N = 1 → σ y = y^a) :
      σ (σ z) = ψ ((a:ZMod N)^2) := by
    rw [power _ prim.pow_eq_one,map_pow,power _ prim.pow_eq_one,← pow_mul,sq,← Nat.cast_mul]
    exact (zmodChar_apply' prim.pow_eq_one _).symm
  have ex (i : L) : ∃ v : (ZMod N)ˣ, ψ ((v:ZMod N)^2) = z * (t i)⁻¹ := by
    obtain ⟨σ,e⟩ := h.shift root i
    obtain ⟨a,ha,_,power⟩ := CubicMultiplier.residue σ.toRingEquiv N
    refine ⟨ZMod.unitOfCoprime a ha,?_⟩
    have eq := congrArg (fun y : ℂ => (y^24)^k) e
    simp only [mul_pow,← map_pow,form] at eq
    change σ (σ z)*t i = z at eq
    rw [← div_eq_mul_inv]
    exact (eval σ a power).symm.trans ((eq_div_iff (show t i ≠ 0 from
      (Vafa.twistUnit ℂ r i).ne_zero)).mpr eq)
  choose v hv using ex
  let x (i : L) := (v i : ZMod N)^2
  have hit (w : (ZMod N)ˣ) : ∃ j, x j = (w:ZMod N)^2 := by
    obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos r)
      (ZMod.val_coe_unit_coprime w).symm
    obtain ⟨π,_,tw⟩ := squaredGaloisSymmetry r h.modular root σ
    refine ⟨π u,inj ?_⟩
    have eq := congrArg (fun y : ℂ => (y⁻¹^24)^k) (tw (fusionUnitClass ℂ))
    dsimp only at eq
    rw [twistScalar_vacuum_over,one_div,← map_inv₀,← map_inv₀,inv_inv,
      ← map_pow,← map_pow,← map_pow,← map_pow,inv_div,div_pow,div_pow,form] at eq
    have e := eval σ _ act
    rw [ZMod.natCast_zmod_val] at e
    rw [div_eq_mul_inv] at eq
    exact (hv _).trans (eq.symm.trans e)
  have val (i : L) : (t i)⁻¹ = ψ (x i - 1) := by
    rw [map_sub_eq_div,unit,show ψ (x i) = _ from hv i,mul_comm,
      mul_div_cancel_right₀ _ (prim.ne_zero pr.ne_zero)]
  refine ⟨ψ,x,⟨?_,?_,?_,fun i => ⟨v i,rfl⟩,hit⟩,pn,val,c,k,root,unit,form⟩
  · exact ((ZMod.isUnit_iff_coprime 2 N).mpr
      (h.level_coprime.symm.of_dvd_left (by decide : 2 ∣ 6))).ne_zero
  · intro i j e
    exact h.twist_injective (inv_injective (by rw [val,val,e]))
  · apply inj
    rw [show ψ (x u) = _ from hv u,twistScalar_vacuum_over,inv_one,mul_one,unit]

end Action

end CatLib.Transitive
