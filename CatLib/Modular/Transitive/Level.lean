/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:45:46 +08:00
-/
module

public import CatLib.Modular.Transitive.Field
public import CatLib.FusionCategory.Center.BraidedPairLevel
public import CatLib.FusionCategory.Indicators.TwistLevelField
public import CatLib.NumberTheory.CarmichaelBound
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Recovering the twist level from the central charge -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "f" => fusionFPDim ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
namespace Action
variable (h : Action r)
include h

variable {c : ℂ} (root : c^3 = multiplicativeCentralCharge r)
include root

theorem shift (i : L) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (σ c) * t i = c := by
  obtain ⟨σ,act⟩ := h.move i
  obtain ⟨π,move,tw⟩ := squaredGaloisSymmetry r h.modular root σ
  have e : π u = i := by
    apply column_fixed_label r h.modular
    intro j
    rw [← move,ribbonDimension_vacuum,div_one,sMatrix_vacuum_over]
    exact act j
  have ne : c ≠ 0 := (IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r h.modular)
    (by decide : (3:ℕ) ≠ 0)).isUnit.ne_zero
  have z := tw (fusionUnitClass ℂ)
  dsimp only at z
  rw [e,twistScalar_vacuum_over,one_div,map_inv₀,map_inv₀,inv_eq_one_div,div_eq_div_iff
    ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr ne)) ne,one_mul,mul_comm] at z
  exact ⟨σ,z.symm⟩

theorem charge_period : orderOf (c^24) = N := by
  have tor : IsOfFinOrder c :=
    IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r h.modular) (by decide : (3:ℕ) ≠ 0)
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul,mul_comm,pow_mul]
    apply pow_twenty_four_of_squared_fixed tor.pow
    intro σ
    obtain ⟨π,_,tw⟩ := squaredGaloisSymmetry r h.modular root σ
    have per := (ribbonTwistLevel_dvd_iff r _).mp (dvd_refl N)
    have a := congrArg (· ^ N) (tw (fusionUnitClass ℂ))
    rw [← map_pow,← map_pow,div_pow,div_pow,per,per,one_div,map_inv₀,map_inv₀,inv_inj] at a
    exact a
  · apply (ribbonTwistLevel_dvd_iff r _).mpr
    intro i
    obtain ⟨σ,act⟩ := h.shift root i
    let z := c ^ orderOf (c^24)
    have zt : z^24 = 1 := by unfold z; rw [← pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one]
    obtain ⟨a,ha,_,power⟩ := CubicMultiplier.residue σ.toRingEquiv 24
    have cop : IsUnit (a : ZMod 24) := (ZMod.isUnit_iff_coprime a 24).mpr ha
    have aa : (a:ZMod 24)^2 = 1 :=
      (by decide : ∀ x : ZMod 24, IsUnit x → x^2 = 1) _ cop
    have e : σ (σ z) = z := by
      have mod : a*a ≡ 1 [MOD 24] := (ZMod.natCast_eq_natCast_iff ..).mp
        (by rw [Nat.cast_mul,← sq,aa,Nat.cast_one])
      change σ.toRingEquiv (σ.toRingEquiv z) = z
      rw [power z zt,map_pow,power z zt,← pow_mul,pow_eq_pow_of_modEq mod zt,pow_one]
    have b := congrArg (· ^ orderOf (c^24)) act
    rw [mul_pow,← map_pow,← map_pow] at b
    change σ (σ z) * _ = z at b
    rw [e] at b
    exact mul_left_cancel₀ (pow_ne_zero _ tor.isUnit.ne_zero)
      (b.trans (mul_one z).symm)

attribute [local instance] centerRigid

theorem fixed_charge (σ : ℂ ≃ₐ[ℚ] ℂ) (fix : ∀ z : ℂ, z^N = 1 → σ z = z) :
    σ (σ c) = c := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let P := r.toBraidingTwist.toPivotal
  let R := ribbonCenterOfSpherical ℂ P r.isSpherical
  have ht : CenterTwistInducedBy P R.toBraidingTwist := centerBraidingTwist_induced P
  have level := braidedPairTwistLevel r P (fun _ => rfl) (hopfLinkCharacter_injective_of_isModular
    r h.modular) R ht r.isSpherical
  let K := indicatorValueField ℂ N
  have e : σ.toAlgHom.comp K.val = K.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro z hz
    exact fix _ hz
  have fixed (i : L) : σ (d i) = d i := DFunLike.congr_fun e
    (⟨d i,pivotalDimension_mem_twistLevelField P r.isSpherical R ht
      ((ribbonTwistLevel_dvd_iff R N).mp level.dvd) i.rep⟩ : K)
  obtain ⟨π,move,tw⟩ := squaredGaloisSymmetry r h.modular root σ
  have vac : π u = u := by
    apply column_fixed_label r h.modular
    intro j
    rw [← move,ribbonDimension_vacuum,div_one,sMatrix_vacuum_over]
    exact fixed j
  have a := tw (fusionUnitClass ℂ)
  dsimp only at a
  rw [vac,twistScalar_vacuum_over,one_div,map_inv₀,map_inv₀,inv_inj] at a
  exact a

omit root in
theorem level_coprime : Nat.Coprime N 6 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3:ℕ))
  have per := h.charge_period hc
  have fin : IsOfFinOrder c :=
    IsOfFinOrder.of_pow (hc.symm ▸ centralCharge_torsion r h.modular) (by decide : (3:ℕ) ≠ 0)
  by_contra bad
  obtain ⟨p,hp,dvN,b⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨m,hm⟩ := dvN
  let w := 12*m
  have dw : N ∣ w := by
    rw [hm]
    exact Nat.mul_dvd_mul (b.trans (by decide : 6 ∣ 12)) (dvd_refl _)
  have dw2 : 24*N ∣ w^2 := by
    obtain ⟨j,hj⟩ := b
    refine ⟨j*m,?_⟩
    unfold w
    rw [hm,show 24*(p*m)*(j*m) = 24*(p*j)*m^2 by ring,← hj]
    ring
  have cop : (24*N).Coprime (1+w) := by
    have cw : w.Coprime (1+w) := by simp
    exact (cw.pow_left 2).of_dvd_left dw2
  obtain ⟨σ,a⟩ := CyclotomicProjection.power_automorphism (Nat.mul_pos (by decide : 0 < 24)
    (ribbonTwistLevel_pos r)) cop
  have eq := h.fixed_charge hc σ (by
    intro z hz
    rw [a _ (by rw [Nat.mul_comm,pow_mul,hz,one_pow]),pow_add,pow_one,
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hz).trans dw),mul_one])
  have pn : c^(24*N) = 1 := by rw [pow_mul,← per,pow_orderOf_eq_one]
  rw [a _ pn,map_pow,a _ pn,← pow_mul,show (1+w)*(1+w) = 1+24*m+w^2 by unfold w;ring,
    pow_add,orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one pn).trans dw2),mul_one,pow_add,pow_one,pow_mul] at eq
  have dv := orderOf_dvd_of_pow_eq_one (mul_left_cancel₀ fin.isUnit.ne_zero
    (eq.trans (mul_one c).symm))
  rw [per] at dv
  have pos := ribbonTwistLevel_pos r
  have mp : 0 < m := by
    by_contra! h0
    rw [show m = 0 by omega,mul_zero] at hm
    omega
  have lt := Nat.mul_lt_mul_of_pos_right hp.one_lt mp
  rw [one_mul,← hm] at lt
  exact (Nat.not_dvd_of_pos_of_lt mp lt) dv

end Action

end CatLib.Transitive
