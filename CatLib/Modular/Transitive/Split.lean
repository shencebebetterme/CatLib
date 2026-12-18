/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:15:06 +08:00
-/
module

public import CatLib.Modular.Transitive.Local

/-! # Rank-one rectangles in modular data at coprime levels -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix Module
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

variable {N : ℕ}

variable {ρ : SL(2,ZMod N) →* PGL(I,ℂ)} {S T : GL I ℂ} {f : I → ℂ}

theorem bezout {G : Type*} [Group G] (x : G) {p m : ℕ} (cop : p.Coprime m) :
    (x^p)^p.gcdA m * (x^m)^p.gcdB m = x := by
  rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,← zpow_add,
    ← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one,Nat.cast_one,zpow_one]

theorem inversion_word (R : Type*) [CommRing R] :
    CongruenceProjection.upper 1 * (CongruenceProjection.inversion R *
      CongruenceProjection.upper 1 * (CongruenceProjection.inversion R)⁻¹) *
      CongruenceProjection.upper 1 = (CongruenceProjection.inversion R)⁻¹ := by
  rw [opposite,eq_inv_iff_mul_eq_one]
  apply Subtype.ext
  change !![1,(1:R);0,1] * !![1,0;-1,1] * !![1,1;0,1] * !![0,-1;1,0] = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

namespace System
variable (h : System ρ S T f)
include h

theorem split {p m : ℕ} (hm : N = p*m) (cop : p.Coprime m) :
    ∃ X Y : GL I ℂ, S = X*Y ∧ Commute (T^p) X ∧ Commute (T^m) Y := by
  let B := S*T*S⁻¹
  have rel : π (T*B*T) = π S⁻¹ := by
    have w := congrArg ρ (inversion_word (ZMod N))
    simp only [map_mul,map_inv,h.hs,h.ht] at w
    simpa only [B,map_mul,map_inv] using w
  let x := (B^m)^p.gcdB m
  let y := (B^p)^p.gcdA m
  have eq : y*x = B := bezout B cop
  obtain ⟨a,ha⟩ := lifts rel
  have cx : Commute (T^p) x := (h.separate hm cop).zpow_right _
  have cy : Commute (T^m) y := (h.separate (hm.trans (mul_comm _ _)) cop.symm).zpow_right _
  refine ⟨(x*T)⁻¹,(T*y)⁻¹ * sc a,?_,(cx.mul_right ((Commute.refl T).pow_left _)).inv_right,
    ((((Commute.refl T).pow_left _).mul_right cy).inv_right).mul_right
      (Subgroup.mem_center_iff.mp (ProjGenLinGroup.mk_eq_one.mp (ProjGenLinGroup.mk_scalar _)) _)⟩
  calc
    S = (T*B*T)⁻¹ * sc a := by rw [ha];group
    _ = _ := by rw [← eq];group

theorem entry_support {X : GL I ℂ} {n : ℕ} (c : Commute (T^n) X) {i j : I}
    (nz : X.val i j ≠ 0) : f i ^ n = f j ^ n := by
  have e := congrArg Units.val c.eq
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,h.val,diagonal_pow] at e
  have eq := congrArg (fun M => M i j) e
  rw [diagonal_mul,mul_diagonal,mul_comm (X.val i j)] at eq
  exact mul_right_cancel₀ nz eq

theorem rectangle {p m : ℕ} (hm : N = p*m) (cop : p.Coprime m)
    (inj : Function.Injective f) (nz : ∀ i j, S.val i j ≠ 0)
    {u : I} (vac : f u = 1) (left : ∃ i, f i ^ p ≠ 1) (right : ∃ i, f i ^ m ≠ 1) :
    ∃ i j, i ≠ u ∧ j ≠ u ∧ S.val i j * S.val u u = S.val i u * S.val u j := by
  obtain ⟨X,Y,e,cx,cy⟩ := h.split hm cop
  have cross (i j : I) : ∃ k, f i ^ p = f k ^ p ∧ f k ^ m = f j ^ m := by
    have ne := nz i j
    rw [e,Units.val_mul,mul_apply] at ne
    obtain ⟨k,_,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact ⟨k,h.entry_support cx (left_ne_zero_of_mul a),h.entry_support cy (right_ne_zero_of_mul a)⟩
  obtain ⟨l,nl⟩ := left
  obtain ⟨r,nr⟩ := right
  obtain ⟨i,ip,im⟩ := cross u r
  obtain ⟨j,jp,jm⟩ := cross l u
  have single (a b : I) (ap : f u ^ p = f a ^ p) (bm : f b ^ m = f u ^ m) :
      S.val a b = X.val a u * Y.val u b := by
    rw [e,Units.val_mul,mul_apply]
    apply Finset.sum_eq_single_of_mem u (Finset.mem_univ _)
    intro k _ ne
    by_contra non
    have ep := ap.trans (h.entry_support cx (left_ne_zero_of_mul non))
    have em := (h.entry_support cy (right_ne_zero_of_mul non)).trans bm
    rw [vac,one_pow] at ep em
    have o := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ep.symm) (orderOf_dvd_of_pow_eq_one em)
    rw [cop.gcd_eq_one] at o
    exact ne (inj ((orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one o)).trans vac.symm))
  refine ⟨i,j,fun he => nr (by rw [← im,he,vac,one_pow]),
    fun he => nl (by rw [jp,he,vac,one_pow]),?_⟩
  rw [single i j ip jm,single u u rfl rfl,single i u ip rfl,single u j rfl jm]
  ring

end System

end CatLib.TranslationSpectrum
