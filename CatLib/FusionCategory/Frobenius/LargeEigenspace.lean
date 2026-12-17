/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:06:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralizerSwap
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.GroupTheory.OrderOfElement

/-! # Bounding a centralizer by the largest geometric multiplicity

Strip one eigenspace at a time. The resulting operator is the
restriction to the image of the shifted operator. Its eigenspaces
embed in the original ones, so the same bound works at each step.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def cyclotomic (A : End ℂ V) : Prop :=
  ∀ z : ℂ, ∀ v : V, v ≠ 0 → A v = z • v → IsOfFinOrder z

theorem root_ne {z : ℂ} (h : IsOfFinOrder z) : z ≠ 0 := by
  obtain ⟨n,hn,e⟩ := h.exists_pow_eq_one
  rintro rfl
  rw [zero_pow hn.ne'] at e
  exact zero_ne_one e

theorem root_inv {z : ℂ} (h : IsOfFinOrder z) : IsOfFinOrder z⁻¹ := by
  obtain ⟨n,hn,e⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [inv_pow,e,inv_one]⟩

theorem cyclotomic.scale {A : End ℂ V} (h : cyclotomic A) {a : ℂ} (ha : IsOfFinOrder a) :
    cyclotomic (a • A) := by
  intro z v hv e
  change a • A v = z • v at e
  have b : A v = (a⁻¹*z) • v := by rw [mul_smul,← e,inv_smul_smul₀ (root_ne ha)]
  simpa only [mul_inv_cancel_left₀ (root_ne ha)] using ha.mul (h _ _ hv b)

theorem cyclotomic.of_power {A : End ℂ V} {r : ℕ} (hr : 0 < r) (p : A^r = 1) :
    cyclotomic A := by
  intro z v hv e
  have aux (m : ℕ) : (A^m) v = z^m • v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',End.mul_apply,ih,map_smul,e,smul_smul,pow_succ]
  have t := aux r
  rw [p,End.one_apply] at t
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,smul_left_injective ℂ hv (t.symm.trans (one_smul _ _).symm)⟩

theorem cyclotomic.injective {A : End ℂ V} (h : cyclotomic A) : Function.Injective A := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v e
  by_contra ne
  exact root_ne (h 0 v ne (by rw [e,zero_smul])) rfl

def mult (A : End ℂ V) (z : ℂ) := finrank ℂ (LinearMap.ker (A - z • 1))

theorem mem_shift {A : End ℂ V} {z : ℂ} {v : V} :
    v ∈ LinearMap.ker (A - z • 1) ↔ A v = z • v := by
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,sub_eq_zero]

variable [FiniteDimensional ℂ V]

private theorem positive_eigen (A : End ℂ V) [Nontrivial V] : ∃ z, 0 < mult A z := by
  obtain ⟨z,hz⟩ := A.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  refine ⟨z,finrank_pos_iff.mpr ⟨⟨⟨v,mem_shift.mpr hv.apply_eq_smul⟩,0,?_⟩⟩⟩
  exact fun e => hv.2 (congrArg Subtype.val e)

theorem cent_bound (A : End ℂ V) (m : ℕ) (bound : ∀ z, mult A z ≤ m) :
    cent A ≤ finrank ℂ V * m := by
  induction hn : finrank ℂ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases small : n ≤ m
    · have t := (central A).finrank_le
      rw [finrank_linearMap, hn] at t
      exact t.trans (Nat.mul_le_mul_left _ small)
    let : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℂ V)
    obtain ⟨z,hz⟩ := positive_eigen A
    let B := A - z • 1
    let U := LinearMap.range B
    let C : End ℂ U := B.rangeRestrict.comp U.subtype
    have eq : finrank ℂ U + mult A z = n := B.finrank_range_add_finrank_ker.trans hn
    have le (w : ℂ) : mult C w ≤ m := by
      let L : LinearMap.ker (C - w • 1) →ₗ[ℂ] LinearMap.ker (A - (w+z) • 1) :=
        (U.subtype.comp (LinearMap.ker (C - w • 1)).subtype).codRestrict _ fun x => by
          apply mem_shift.mpr
          have e : A x.val.val - z • x.val.val = w • x.val.val :=
            congrArg Subtype.val (mem_shift.mp x.property)
          exact (eq_add_of_sub_eq e).trans (add_smul _ _ _).symm
      exact (LinearMap.finrank_le_finrank_of_injective (f := L)
        (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))).trans (bound _)
    have ind : cent C ≤ finrank ℂ U * m := ih _ (by omega : finrank ℂ U < _) C le rfl
    have swap : cent B = cent C + (finrank ℂ V - finrank ℂ U)^2 :=
      cent_swap U.subtype B.rangeRestrict Subtype.val_injective B.surjective_rangeRestrict
    rw [← cent_translate A z,show cent (A - z • 1) = _ from swap,
      show finrank ℂ V - finrank ℂ U = mult A z by omega,← eq,add_mul,pow_two]
    exact Nat.add_le_add ind (Nat.mul_le_mul_left _ (bound z))

theorem large_eigen [Nontrivial V] {A : End ℂ V} (h : cyclotomic A) :
    ∃ z, IsOfFinOrder z ∧ cent A ≤ finrank ℂ V * mult A z := by
  have ex : ∃ k : ℕ, ∃ z, finrank ℂ V - mult A z = k := ⟨_,0,rfl⟩
  obtain ⟨z,eq⟩ := Nat.find_spec ex
  have bound (w) : mult A w ≤ mult A z := by
    have a := Nat.find_min' ex ⟨w,rfl⟩
    have b : mult A w ≤ finrank ℂ V := Submodule.finrank_le _
    omega
  obtain ⟨w,hw⟩ := positive_eigen A
  have nz : 0 < mult A z := hw.trans_le (bound w)
  have : Nontrivial (LinearMap.ker (A - z • 1)) := finrank_pos_iff.mp nz
  obtain ⟨v,hv⟩ := exists_ne (0 : LinearMap.ker (A - z • 1))
  exact ⟨z,h z v.val (fun e => hv (Subtype.ext e)) (mem_shift.mp v.property),cent_bound A _ bound⟩

end CatLib.Frobenius.Reflection
