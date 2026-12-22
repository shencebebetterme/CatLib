/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:33:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Stabilizer
public import CatLib.Modular.WZW.IndecomposableTrace

/-! # Stabilizers of columns preserve torus points up to the finite Weyl group -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k
open LieTheory.Affine AlternatingFourier

theorem affine_iff_phases (w : t.WeylGroup) (a b : Fin t.rank → ℕ) :
    t.affineRelated k w a b ↔ ∀ y : t.levelForm.lattice,
      t.probePhase k a (t.onLattice w y) = t.probePhase k b y := by
  let F := t.levelForm
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  have inv := levelBicharacter_invariant F.form F.symmetric F.lattice κ
    (fun (_ : t.WeylGroup) _ => rfl) (fun w x y => F.invariant w x y)
  have inj : Function.Injective B := by
    refine levelBicharacter_injective _ _ _ _ (t.base ℝ).toCoweightBasis F.nondegenerate ?_
    rw [← LevelForm.corootSpan_eq (t.base ℝ)]
  refine (t.affineRelated_iff k w a b).trans ?_
  change q (t.shiftWeight a) = w • q (t.shiftWeight b) ↔
    ∀ y, B (q (t.shiftWeight a)) (w • q y) = B (q (t.shiftWeight b)) (q y)
  constructor
  · intro h y
    rw [h]
    exact inv _ _ _
  intro h
  apply inj
  ext z
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (w⁻¹ • z)
  have e : w • q y = z := by rw [show q y = _ from hy,smul_inv_smul]
  rw [← e,h,inv]

namespace ScaledForm
variable (A : ScaledForm t d)

include A in
theorem phase_power (σ : ℂ ≃+* ℂ) (b : Weight t k) :
    ∃ u : Fin t.rank → ℕ, ∀ y : t.levelForm.lattice,
      σ (t.phase k b y) = t.probePhase k u y := by
  obtain ⟨a,c,g⟩ := power_exists (Nat.mul_pos A.pos (t.shiftedLevel_pos k)) σ
  have p : 0 < a.val := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    rw [e,Nat.coprime_zero_left] at c
    have t₁ : 1 < κ := t.one_lt_dualCoxeter.trans_le (Nat.le_add_left _ k)
    have t₂ := Nat.le_mul_of_pos_left (t.shiftedLevel k) A.pos
    omega
  let u := fun i => a.val * (b.val i+1)-1
  have e : (t.shiftWeight u).val = (a.val : ℝ) • b.shifted.val := by
    apply sub_eq_zero.mp
    apply t.levelForm.nondegenerate.1
    intro x
    rw [LinearMap.map_sub₂,sub_eq_zero,pi_eq_sum_univ' x,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,LinearMap.map_smul₂,smul_eq_mul,
      ← t.dynkinCoordinates_apply,← t.dynkinCoordinates_apply]
    simp only [shiftWeight,Weight.shifted,Equiv.apply_symm_apply,u]
    rw [Nat.cast_sub (Nat.mul_pos p (Nat.succ_pos _))]
    push_cast
    ring
  refine ⟨u,fun y => ?_⟩
  have pow : σ (t.phase k b y) = t.phase k b y ^ a.val := by
    rw [← Equiv.symm_apply_apply t.dynkinCoordinates y,A.phase,map_zpow₀,g,
      ← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm (a.val : ℤ)]
  rw [pow]
  change (Complex.exp ((t.levelForm.form b.shifted y / κ : ℝ) *
    (2 * (Real.pi : ℂ) * Complex.I))) ^ a.val =
      Complex.exp ((t.levelForm.form (t.shiftWeight u) y / κ : ℝ) * (2 * (Real.pi : ℂ) * Complex.I))
  rw [e,LinearMap.map_smul₂,smul_eq_mul,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

include A in
theorem orbit (σ : ℂ ≃+* ℂ) (b : Weight t k)
    (fix : ∀ a : Weight t k, σ (t.character k a.val b) = t.character k a.val b) :
    ∃ w : t.WeylGroup, ∀ y : t.levelForm.lattice,
      σ (t.phase k b y) = t.phase k b (t.onLattice w y) := by
  obtain ⟨u,h⟩ := A.phase_power σ b
  rcases t.affine_reduce k u with ⟨w,c,hw⟩|⟨w,hw,neg⟩
  · have eq : b=c := by
      apply Weight.actualCharacter_separates
      intro a
      rw [← t.probeValue_integrable k a c,← t.probeValue_affine a.integrableModule hw,
        a.actualCharacter_eq b (t.characters a),← fix,a.actualCharacter_eq b (t.characters a) |>.symm]
      let := a.alcoveFintype
      let : Fintype a.integrableModule.obj.Index := a.alcoveFintype
      rw [Weight.actualCharacter,t.probeValue_eq,map_sum]
      exact sum_congr rfl fun i _ => h _
    subst c
    refine ⟨w⁻¹,fun y => ?_⟩
    have f := (affine_iff_phases w u b.val).mp hw (t.onLattice w⁻¹ y)
    rw [← t.onLattice_mul,mul_inv_cancel,onLattice_one,← h] at f
    exact f
  have r : t.affineRelated k w b.val b.val := by
    apply (affine_iff_phases _ _ _).mpr
    intro y
    apply σ.injective
    change σ (t.phase k b _) = σ (t.phase k b y)
    rw [h,h]
    exact (affine_iff_phases _ _ _).mp hw _
  have one : t.affineRelated k 1 b.val b.val := (affine_iff_phases _ _ _).mpr (fun _ => rfl)
  have e := (t.affineRelated_unique k (b := b) (c := b) r one).2
  rw [e,map_one] at neg
  norm_num at neg

end ScaledForm
end CatLib.WZW
