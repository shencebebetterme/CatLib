/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:24:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.AverageCoefficient
public import CatLib.FusionCategory.NearIntegral.CommutatorObstruction

/-! # An order-three element acting in opposite cycles

Number the ordinary simples by 0,…,6 and the exceptional simple by 7.
The first three labels form a cyclic group. The generator fixes 3 and
acts on 4,5,6 by opposite three-cycles on the two sides.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory GrothendieckRing FusionCenter FusionCenter.Restriction Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "K" => GrothendieckRing C
variable (e : Fin 8 ≃ SimpleClass C)
set_option quotPrecheck false
local notation "b" => fun i : Fin 8 => of (e i).rep
local notation "c" => fun (x : K) (i : Fin 8) => (simpleBasis ℂ).repr x (e i)

structure ThreeCycle : Prop where
  unit : b 0 = 1
  left : ∀ i, b 1 * b i = b (![1,2,0,3,5,6,4,7] i)
  right : ∀ i, b i * b 1 = b (![1,2,0,3,6,4,5,7] i)

namespace ThreeCycle

theorem coordinates (x : K) : x = ∑ i : Fin 8, c x i • b i := by
  simpa only [← Equiv.sum_comp e,simpleBasis_apply] using
    ((simpleBasis ℂ).sum_repr x).symm

variable {e} (T : ThreeCycle e)
include T

theorem orbit (x : K) (eq : b 1 * x = x * b 1) :
    c x 4 = c x 5 ∧ c x 5 = c x 6 := by
  have E := coordinates e x
  conv_lhs at eq => rhs; rw [E]
  conv_rhs at eq => lhs; rw [E]
  simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,T.left,T.right] at eq
  have a := congrArg (fun z : K => c z 6) eq
  have d := congrArg (fun z : K => c z 4) eq
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at a d
  simp only [map_add,map_zero,map_zsmul,Finsupp.smul_apply,Finsupp.add_apply] at a d
  norm_num [Matrix.cons_val,Finsupp.smul_apply,
    Finsupp.add_apply,-simpleBasis_apply,← simpleBasis_apply ℂ,Finsupp.single_apply] at a d
  exact ⟨a.symm,d.symm⟩

theorem difference (x : K) (eq : b 1 * x = x * b 1) (a : c x 0 = 8)
    (d : c x 1 = 2) (f : c x 2 = 2) :
    x * (b 1 - 1) = (6 : ℤ) • (b 1 - 1) := by
  obtain ⟨p,q⟩ := T.orbit x eq
  conv_lhs => lhs; rw [coordinates e x]
  rw [mul_sub,mul_one,sum_mul]
  simp only [smul_mul_assoc,T.right]
  norm_num [Fin.sum_univ_succ,Matrix.cons_val,a,d,f,p,q,T.unit]
  noncomm_ring
  norm_num

theorem trace_values : c averageUnit 0 = 8 ∧ c averageUnit 1 = 2 ∧ c averageUnit 2 = 2 := by
  have two : b 2 = b 1 * b 1 := (T.left 1).symm
  have tw (j : Fin 8) : b 2 * b j =
      b (![1,2,0,3,5,6,4,7] (![1,2,0,3,5,6,4,7] j)) := by
    rw [two,mul_assoc,T.left,T.left]
  simp only [averageUnit_coefficient,← e.sum_comp,T.unit,one_mul,T.left,tw]
  norm_num [Fin.sum_univ_succ,Matrix.cons_val,-simpleBasis_apply,← simpleBasis_apply ℂ,Finsupp.single_apply]
  decide +kernel

theorem eigen :
    b 1 * b 4 ≠ b 4 * b 1 ∧
    averageUnit * (b 1 * b 4 - b 4 * b 1) = (6:ℤ) • (b 1 * b 4 - b 4 * b 1) := by
  have z : b 1 * averageUnit = averageUnit * b 1 :=
    (of_tensor ..).symm.trans ((of_iso ((centralInductionObj ℂ (𝟙_ C)).2.β (e 1).rep).symm).trans (of_tensor ..))
  obtain ⟨a,d,f⟩ := T.trace_values
  have u := T.difference _ z a d f
  have w : b 1 * b 4 - b 4 * b 1 = -((b 1 - 1) * b 5) := by
    rw [sub_mul,one_mul,T.left,T.left,T.right]
    change b 5 - b 6 = -(b 6 - b 5)
    abel
  constructor
  · rw [T.left,T.right]
    change b 5 ≠ b 6
    simp only [← simpleBasis_apply ℂ,ne_eq,(simpleBasis ℂ).injective.eq_iff,e.injective.eq_iff]
    decide
  · rw [w,mul_neg,← mul_assoc,u,smul_mul_assoc,smul_neg]


omit T in
private theorem ordinary_sum (f : I → ℤ) :
    ∑ i ∈ univ.erase (e 7), f i =
      f (e 0) + f (e 1) + f (e 2) + f (e 3) + f (e 4) + f (e 5) + f (e 6) := by
  have q := sum_erase_add univ f (mem_univ (e 7))
  rw [← e.sum_comp] at q
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at q
  change _ = f (e 0) + (f (e 1) + (f (e 2) + (f (e 3) + (f (e 4) + (f (e 5) + (f (e 6) + (f (e 7) + 0))))))) at q
  omega

/-- Covers both integral noncommutative seven-label tables with d = 2,4.
Only the order-three translations and dimensions are needed. -/
theorem impossible (h : IsNearIntegralAt ℂ (e 7))
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) (d : ℕ)
    (dim : ∀ i : Fin 8, i ≠ 7 →
      fusionFPDim ℂ (e i).rep = (![1,1,1,3,(d:ℝ),d,d,0] i)) :
    False := by
  obtain ⟨ne,a⟩ := T.eigen
  obtain ⟨v,Y,hv,vr,comm,m,_,q⟩ := h.commutator_obstruction irr _ _ ne 6 a
  rw [Nat.card_congr e.symm,Nat.card_fin] at vr
  have v2 : v = 2 := by nlinarith
  subst v
  let n (i : I) := fusionMultiplicity ℂ i.rep (e 7).rep (e 7).rep
  let y (i : I) := Module.finrank ℂ (i.rep ⟶ Y)
  have val (j : Fin 8) (hj : j ≠ 7) :
      n (e j) = ![1,1,1,3,d,d,d,0] j := by
    have eq := (h.fusion_natural (e.injective.ne hj)).symm.trans (dim j hj)
    fin_cases j <;> first | exact (hj rfl).elim | (norm_num [Matrix.cons_val] at eq ⊢; exact_mod_cast eq)
  have low (j : Fin 8) (hj : j.val < 3) : y (e j) = 0 := by
    have n1 : n (e j) = 1 := by
      rw [val _ (by omega)]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> rfl
    have le : 2 * y (e j) ≤ n (e j) := m _ (e.injective.ne (by omega))
    omega
  have E : b 1 * of Y = of Y * b 1 := by
    obtain ⟨w⟩ := comm (e 1) (e.injective.ne (by decide))
    rw [← of_tensor,← of_tensor,of_iso w.symm]
  obtain ⟨p4,p5⟩ := T.orbit (of Y) E
  simp only [repr_of,Int.natCast_inj] at p4 p5
  change y (e 4) = y (e 5) at p4
  change y (e 5) = y (e 6) at p5
  change 6 * (∑ i ∈ univ.erase (e 7), (y i : ℤ) * n i) =
    ((2:ℕ):ℤ) * ∑ i ∈ univ.erase (e 7), (n i : ℤ)^2 at q
  rw [ordinary_sum,ordinary_sum] at q
  norm_num [low 0 (by decide),low 1 (by decide),low 2 (by decide),
    val 0 (by decide),val 1 (by decide),val 2 (by decide),val 3 (by decide),
    val 4 (by decide),val 5 (by decide),val 6 (by decide),Matrix.cons_val,p4,p5] at q
  have eq : (3:ZMod 3) * ((y (e 3) : ZMod 3) + y (e 6) * d) = 4 + (d:ZMod 3)^2 := by
    have t : (3:ℤ) * (y (e 3) + (y (e 6) : ℤ) * d) = 4 + (d:ℤ)^2 := by linarith
    simpa only [map_mul,map_add,map_ofNat,map_pow,Int.coe_castRingHom,Int.cast_natCast] using congrArg (Int.castRingHom (ZMod 3)) t
  rw [show (3:ZMod 3) = 0 by decide,zero_mul] at eq
  generalize (d : ZMod 3) = l at eq
  revert eq
  exact (by decide : ∀ l : ZMod 3, ¬ (0 = 4 + l ^ 2)) l

end ThreeCycle
end CatLib.IsNearIntegralAt
