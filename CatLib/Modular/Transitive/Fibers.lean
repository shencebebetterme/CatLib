/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:00:44 +08:00
-/
module

public import CatLib.Modular.Transitive.Diagonal

/-! # The kernel of the square map acts transitively on each twist fiber -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped MatrixGroups
set_option maxHeartbeats 460000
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

theorem phase_order {c : ℂ} (root : c^3 = multiplicativeCentralCharge r) (i : L) :
    orderOf ((c / t i)^24) = N := by
  obtain ⟨σ,e⟩ := h.shift root i
  have non : t i ≠ 0 := (Vafa.twistUnit ℂ r i).ne_zero
  rw [← (eq_div_iff non).mpr e,← map_pow,← map_pow]
  exact (orderOf_injective σ.toMonoidHom σ.injective _).trans
    ((orderOf_injective σ.toMonoidHom σ.injective _).trans (h.charge_period root))

theorem fiber_iff (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm L)
    (move : ∀ i j, σ (S i j / d i) = S (π i) j / d (π i))
    {a : ℕ} (v : (ZMod N)ˣ) (hv : (a:ZMod N) = (v:ZMod N))
    (power : ∀ z : ℂ, z^N = 1 → σ z = z^a) (i : L) :
    t (π i) = t i ↔ v^2 = 1 := by
  obtain ⟨c,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3:ℕ))
  let z (j : L) := (c / t j)^24
  have ord (j : L) : orderOf (z j) = N := h.phase_order root _
  have per : z i ^ N = 1 := by rw [← ord i,pow_orderOf_eq_one]
  have tw := congrArg (fun y : ℂ => y⁻¹^24)
    (ribbon_galois_normalized_twists r h.modular root σ.toRingEquiv π move i)
  change (σ (σ (t i / c)))⁻¹^24 = (t (π i) / c)⁻¹^24 at tw
  rw [← map_inv₀,← map_inv₀,inv_div,inv_div,← map_pow,← map_pow] at tw
  change σ (σ (z i)) = z (π i) at tw
  rw [power _ per,map_pow,power _ per,← pow_mul] at tw
  have eq : z (π i) = z i ↔ v^2 = 1 := by
    rw [← tw]
    conv_lhs => rhs; rw [← pow_one (z i)]
    rw [(isOfFinOrder_iff_pow_eq_one.mpr ⟨_,ribbonTwistLevel_pos r,per⟩).pow_eq_pow_iff_modEq,
      ord,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,hv,Nat.cast_one,← sq]
    rw [Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one]
  refine ⟨fun e => eq.mp (by unfold z;rw [e]),fun e => ?_⟩
  have same := eq.mpr e
  have cn := (IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r h.modular)
    (by decide : (3:ℕ) ≠ 0)).isUnit.ne_zero
  have tn (j : L) : t j ≠ 0 := (Vafa.twistUnit ℂ r j).ne_zero
  unfold z at same
  rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ (tn _)) (pow_ne_zero _ (tn _))] at same
  have e24 := mul_left_cancel₀ (pow_ne_zero _ cn) same
  have cop := (h.level_coprime.pow_right 3).of_dvd_right (by decide : 24 ∣ 6^3)
  have pw := (ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _)
  have o : orderOf (t i / t (π i)) ∣ 1 := by
    rw [← cop.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one
      (by rw [div_pow,pw,pw,div_one])) (orderOf_dvd_of_pow_eq_one
        (by rw [div_pow,e24,div_self (pow_ne_zero _ (tn _))]))
  exact ((div_eq_one_iff_eq (tn _)).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one o))).symm

theorem fiber_move (ρ : SL(2,ZMod (ribbonTwistLevel r)) →* PGL(SimpleClass C,ℂ))
    (hs : ρ (CongruenceProjection.inversion (ZMod N)) = ρ₀ (ribbonHopfGL r h.modular))
    (ht : ρ (CongruenceProjection.upper 1) = ρ₀ (ribbonTranslationGL r))
    (i j : L) (same : t i = t j) :
    ∃ (v : (ZMod N)ˣ) (G : GL L ℂ) (a : ℂ), v^2 = 1 ∧ ρ (CongruenceProjection.diagonal v) = ρ₀ G ∧
      a ≠ 0 ∧ ∀ x : L → ℂ, TranslationSpectrum.act G x i = a * x j := by
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  obtain ⟨τ,ti⟩ := h.move i
  obtain ⟨η,tj⟩ := h.move j
  let σ := τ.symm.trans η
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r h.modular σ.toRingEquiv
  have ij : π i = j := by
    apply column_fixed_label r h.modular
    intro k
    rw [← move,← ti,← tj]
    exact congrArg η (τ.symm_apply_apply _)
  obtain ⟨a,cop,_,act⟩ := CubicMultiplier.residue σ.toRingEquiv N
  let v := ZMod.unitOfCoprime a cop
  obtain ⟨G,ε,hg,ne,ev⟩ := h.galois_diagonal ρ hs ht σ π move (a := a) v rfl act
  exact ⟨v,G,ε i,(h.fiber_iff σ π move (a := a) v rfl act i).mp (by rw [ij,same]),
    hg,ne i,fun x => by rw [ev,ij]⟩

theorem vacuum_fixed (ρ : SL(2,ZMod (ribbonTwistLevel r)) →* PGL(SimpleClass C,ℂ))
    (hs : ρ (CongruenceProjection.inversion (ZMod N)) = ρ₀ (ribbonHopfGL r h.modular))
    (ht : ρ (CongruenceProjection.upper 1) = ρ₀ (ribbonTranslationGL r))
     {v : (ZMod N)ˣ} {G : GL L ℂ} (hg : ρ (CongruenceProjection.diagonal v) = ρ₀ G)
    (fix : ∀ x : L → ℂ, TranslationSpectrum.act (ribbonTranslationGL r) x = x →
      TranslationSpectrum.act (ribbonTranslationGL r) (TranslationSpectrum.act G x) =
        TranslationSpectrum.act G x) : v^2 = 1 := by
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  let a := (v:ZMod N).val
  obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos r)
    (ZMod.val_coe_unit_coprime v).symm
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r h.modular σ.toRingEquiv
  have ha : (a:ZMod N) = (v:ZMod N) := ZMod.natCast_zmod_val _
  obtain ⟨Y,ε,hy,ne,ev⟩ := h.galois_diagonal ρ hs ht σ π move v ha act
  obtain ⟨b,rfl⟩ := TranslationSpectrum.lifts (hg.symm.trans hy)
  let x : L → ℂ := Pi.single u 1
  have val (y : L → ℂ) (j : L) :
      TranslationSpectrum.act (ribbonTranslationGL r) y j = (t j)⁻¹ * y j :=
    Matrix.mulVec_diagonal _ _ _
  have tx : TranslationSpectrum.act (ribbonTranslationGL r) x = x := by
    funext j
    rw [val]
    by_cases e : j = u
    · rw [e,twistScalar_vacuum_over,inv_one,one_mul]
    · simp [x,e]
  obtain ⟨j,hj⟩ := π.surjective u
  apply (h.fiber_iff σ π move v ha act j).mp
  have e := congrFun (fix x tx) j
  rw [val,map_mul,Module.End.mul_apply,TranslationSpectrum.scalar_action,
    Pi.smul_apply,smul_eq_mul,ev,hj] at e
  have nn : (b:ℂ) * (ε j * x u) ≠ 0 := mul_ne_zero b.ne_zero (mul_ne_zero (ne j) (by simp [x]))
  rw [hj,twistScalar_vacuum_over]
  exact (inv_eq_one.mp (mul_right_cancel₀ nn (e.trans (one_mul _).symm))).symm

end Action

end CatLib.Transitive
