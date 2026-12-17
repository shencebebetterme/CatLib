/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:44:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HallExistence
public import CatLib.FusionCategory.Deligne.BraidedFactorization
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Sylow decomposition of braided nilpotent fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w
section
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type (max u v)}
  [CategoryTheory.Category.{v} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
  (nil : IsNilpotentFusion C)
local notation "Sub" => ClosedSimpleClasses k C
local notation "N" => natOrder (⊤ : ClosedSimpleClasses k C)
include nil

/-- The largest p-subcategory, characterized by its dimension. -/
def sylowFactor (p : Nat.Primes) : Sub :=
  (hall_existence nil (k := k) (ordProj[p.val] (N)) (ordCompl[p.val] (N))
    ((Nat.coprime_ordCompl p.property (natOrder_pos nil (⊤ : Sub)).ne').pow_left _)
    (Nat.ordProj_mul_ordCompl_eq_self ..).symm).choose

theorem sylow_order (p : Nat.Primes) :
    (sylowFactor k nil p).natOrder = ordProj[p.val] (N) :=
  (hall_existence nil (k := k) (ordProj[p.val] (N)) (ordCompl[p.val] (N))
    ((Nat.coprime_ordCompl p.property (natOrder_pos nil (⊤ : Sub)).ne').pow_left _)
    (Nat.ordProj_mul_ordCompl_eq_self ..).symm).choose_spec.2

theorem le_sylow (p : Nat.Primes) (S : Sub) {a : ℕ} (h : S.natOrder = p.val ^ a) :
    S ≤ sylowFactor k nil p := by
  apply le_of_coprime_index nil le_top le_top (n := ordCompl[p.val] (N))
  · rw [sylow_order,Nat.ordProj_mul_ordCompl_eq_self]
  · rw [h]
    exact (Nat.coprime_ordCompl p.property (natOrder_pos nil (⊤ : Sub)).ne').pow_left _

theorem sylow_unique (p : Nat.Primes) (S : Sub) (h : S.natOrder = ordProj[p.val] (N)) :
    S = sylowFactor k nil p :=
  (le_sylow k nil p S h).eq_or_lt.resolve_right fun lt =>
    (natOrder_strictMono nil lt).ne (h.trans (sylow_order k nil p).symm)

/-- The factor primes are independent. -/
theorem sylow_coprime (p q : Nat.Primes) (ne : p ≠ q) :
    (sylowFactor k nil p).natOrder.Coprime (sylowFactor k nil q).natOrder := by
  rw [sylow_order,sylow_order]
  exact ((Nat.coprime_primes p.property q.property).mpr
    (fun h => ne (Subtype.ext h))).pow _ _

theorem sylow_sup : (⨆ p : Nat.Primes, sylowFactor k nil p) = ⊤ := by
  let J := ⨆ p : Nat.Primes, sylowFactor k nil p
  have dvd : (N) ∣ J.natOrder := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p a hp h
    apply dvd_trans _ (natOrder_dvd nil (le_iSup (sylowFactor k nil) ⟨p,hp⟩))
    rw [sylow_order]
    exact (hp.pow_dvd_iff_dvd_ordProj (natOrder_pos nil (⊤ : Sub)).ne').mp h
  exact (le_top : J ≤ ⊤).eq_or_lt.resolve_right fun lt =>
    (Nat.le_of_dvd (natOrder_pos nil J) dvd).not_gt (natOrder_strictMono nil lt)

/-- The join of the remaining Sylow factors. -/
def sylowRest (p : Nat.Primes) : Sub :=
  ⨆ q : {q : Nat.Primes // q ≠ p}, sylowFactor k nil q.val

theorem rest_le (p : Nat.Primes) (S : Sub)
    (h : (N) = S.natOrder * ordProj[p.val] (N)) : sylowRest k nil p ≤ S := by
  apply iSup_le
  rintro ⟨q,ne⟩
  exact le_of_coprime_index nil le_top le_top h (by
    rw [← sylow_order k nil p]
    exact sylow_coprime k nil q p ne)

theorem sylow_rest_order (p : Nat.Primes) :
    (sylowRest k nil p).natOrder = ordCompl[p.val] (N) := by
  have cop := Nat.coprime_ordCompl p.property (natOrder_pos nil (⊤ : Sub)).ne'
  have e := (Nat.ordProj_mul_ordCompl_eq_self (N) p.val).symm
  obtain ⟨S,_,h⟩ := hall_existence nil (k := k) _ _ (cop.symm.pow_right _) (e.trans (mul_comm ..))
  have sub := rest_le k nil p S (by rw [h]; exact e.trans (mul_comm ..))
  have c : (sylowFactor k nil p).natOrder.Coprime (sylowRest k nil p).natOrder := by
    rw [sylow_order]
    exact (cop.pow_left _).of_dvd_right ((natOrder_dvd nil sub).trans h.dvd)
  have join : sylowFactor k nil p ⊔ sylowRest k nil p = ⊤ := by
    apply top_unique
    rw [← sylow_sup k nil]
    apply iSup_le
    intro q
    by_cases eq : q = p
    · rw [eq]; exact le_sup_left
    exact (le_iSup (fun q : {q : Nat.Primes // q ≠ p} => sylowFactor k nil q.val)
      ⟨q,eq⟩).trans le_sup_right
  have z := order_sup_of_coprime nil _ _ c
  rw [join,sylow_order] at z
  exact Nat.eq_of_mul_eq_mul_left (pow_pos p.property.pos _) (z.symm.trans e)

theorem sylow_factorization (p : Nat.Primes) :
    (sylowFactor k nil p).ExactFactorization (sylowRest k nil p) ∧
      sylowFactor k nil p ≤ (sylowRest k nil p).centralizer := by
  apply hall_factorization nil
  · rw [sylow_order,sylow_rest_order]
    exact (Nat.coprime_ordCompl p.property (natOrder_pos nil (⊤ : Sub)).ne').pow_left _
  · rw [sylow_order,sylow_rest_order,Nat.ordProj_mul_ordCompl_eq_self]

end
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
  ExactFactorization.subBraided productBraiding
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {C : Type (u+1)}
    [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]

/-- DGNO, Theorems 1.1 and 6.12, one prime at a time. Multiplication
identifies the componentwise braided product with C. -/
def sylowEquivalence (nil : IsNilpotentFusion C) (p : Nat.Primes) :
    LinearBraidedEquivalence k
      (FusionProduct k (sylowFactor.{u+1,u,u} k nil p).Category (sylowRest.{u+1,u,u} k nil p).Category) C :=
  (sylow_factorization.{u+1,u,u} k nil p).1.braidedEquivalence (sylow_factorization.{u+1,u,u} k nil p).2

end CatLib.ClosedSimpleClasses
