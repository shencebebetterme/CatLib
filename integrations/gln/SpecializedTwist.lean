/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:50:54 +08:00
-/
import integrations.gln.ResidueComparison

/-! # Finite-order twists of residue Satake parameters
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open Cv Cv.Approximation₂ Cv.CentralCharacter₂
variable {L : Type} [Field L] {F : AdditiveCharacterFrame k K L}
  {r : ℕ} {a : P k K → E}
variable {s : Specialization L E}
    {w : Sat k K L} {Wh : Fam k K (r+2) → L}
    {κ κ' : Fam k K (r+1) → L} {t t' : Fam k K (r+1)}
    {T : Finset (P k K)}

/-- At a coefficient place, nonzero reduction detects units. -/
structure Place (s : Specialization L E) : Prop where
  valuation : ∀ x : L, x ∈ s.O ∨ x⁻¹ ∈ s.O
  units : ∀ x ∈ s.O, s.val x ≠ 0 → x⁻¹ ∈ s.O
  onto : ∀ a : E, ∃ x, s.relates x a

namespace Specialization
theorem neq_zero {x : L} (i : x ∈ s.O) (j : x⁻¹ ∈ s.O) (u : x ≠ 0) : s.val x ≠ 0 := by
  have e := (show s.relates x (s.val x) from ⟨i,rfl⟩).mul
    (show s.relates x⁻¹ (s.val x⁻¹) from ⟨j,rfl⟩)
  rw [mul_inv_cancel₀ u] at e
  exact left_ne_zero_of_mul ((e.2.symm.trans one.2).symm ▸ (one_ne_zero : (1:E) ≠ 0))

theorem multiset_sum {M : Multiset L} (h : ∀ x ∈ M, x ∈ s.O) :
    s.relates M.sum (M.map s.val).sum := by
  induction M using Multiset.induction_on with
  | empty => simpa using (zero (s := s))
  | @cons x M ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact relates.add ⟨h _ (Multiset.mem_cons_self _ _),rfl⟩
      (ih fun y hy => h _ (Multiset.mem_cons_of_mem hy))

end Specialization

theorem Place.pow_mem (P : Place s) {x : L} {m : ℕ}
    (n : 0 < m) (h : x^m ∈ s.O) : x ∈ s.O := by
  obtain i | i := P.valuation x
  · exact i
  obtain _ | m := m
  · omega
  by_cases z : x = 0
  · rw [z];exact s.O.zero_mem
  have e := s.O.mul_mem h (s.O.pow_mem i m)
  rwa [pow_succ',inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero m z),mul_one] at e

def twistAt (F : AdditiveCharacterFrame k K L) (x : P k K) : L :=
  F.ch (piE F.pi (Finsupp.single x 1))

theorem twist_order (hF : F.IsAdmissibleAdditiveCharacterFrame) :
    ∃ m : ℕ, 0 < m ∧ ∀ v, twistAt F v ^ m = 1 := by
  obtain ⟨m,hm,e⟩ := hF.2.2.2.2.2.2.2.2.1.1.exists_pow_eq_one
  refine ⟨m,hm,fun v => ?_⟩
  have h := DFunLike.congr_fun e (piE F.pi (Finsupp.single v 1))
  simpa [twistAt] using congrArg Units.val h

theorem finite_twists (hF : F.IsAdmissibleAdditiveCharacterFrame) :
    (range (twistAt F)).Finite := by
  obtain ⟨m,n,e⟩ := twist_order hF
  refine (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero n (1:L))).subset ?_
  rintro _ ⟨x,rfl⟩
  exact (show Polynomial.IsRoot (Polynomial.X^m - Polynomial.C 1) (twistAt F x) by
    simp [Polynomial.IsRoot,e])

theorem twist_integral (hF : F.IsAdmissibleAdditiveCharacterFrame) (P : Place s) (v) :
    twistAt F v ∈ s.O ∧ (twistAt F v)⁻¹ ∈ s.O ∧ s.val (twistAt F v) ≠ 0 := by
  obtain ⟨m,n,e⟩ := twist_order hF
  have i := P.pow_mem (x := twistAt F v) n (by rw [e];exact s.O.one_mem)
  have j := P.pow_mem (x := (twistAt F v)⁻¹) n (by rw [inv_pow,e,inv_one];exact s.O.one_mem)
  exact ⟨i,j,Specialization.neq_zero i j (Units.ne_zero _)⟩

theorem hC_linear (M : Multiset L) : hC M 1 = M.sum := by
  suffices hC M 0 = 1 ∧ hC M 1 = M.sum from this.2
  induction M using Multiset.induction_on with
  | empty => simp [hC]
  | @cons x M ih =>
    unfold hC at *
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ,ih.1,ih.2,add_comm]

theorem twisted_linear (v : P k K) :
    hC (w.mul (chS F.pi F.ch) v) 1 = twistAt F v * (w v).sum := by
  rw [hC_linear,satake_mul_character_apply,Multiset.sum_map_mul_left (f := fun x => x)]
  simp [twistAt]

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Specialization.multiset_sum, ``Modular.Place.pow_mem, ``Modular.finite_twists,
      ``Modular.twist_integral, ``Modular.hC_linear, ``Modular.twisted_linear] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
