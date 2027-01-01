/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:17:45 +08:00
-/
import integrations.gln.SeriesDeterminants
import integrations.gln.CocycleInverses

/-! # Reversal of the Euler polynomial on a direct summand -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G FunctionFieldLanglands
open ProductFormulaTraceTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R] {J I : Type} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]

def dilate (c : R) : R[X] →ₐ[R] R[X] := aeval (C c * X)

theorem reverse_expand {r : ℕ} (hr : 0 < r) (P : R[X]) :
    (expand R r P).reverse = expand R r P.reverse := by
  unfold reverse
  rw [natDegree_expand,mul_comm P.natDegree]
  generalize P.natDegree = n
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,reflect_add,hp,hq,reflect_add,map_add]
  | monomial i a =>
    have h : revAt (r*n) (r*i) = r * revAt n i := by
      simp only [revAt,Function.Embedding.coeFn_mk,Nat.mul_le_mul_left_iff hr]
      split <;> simp [Nat.mul_sub]
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,expand_X,expand_C,← pow_mul,
      reflect_C_mul_X_pow,reflect_C_mul_X_pow,h,map_mul (expand R r),map_pow,expand_X,expand_C,← pow_mul]

theorem dilate_expand (c : R) (r : ℕ) (P : R[X]) :
    dilate c (expand R r P) = expand R r (dilate (c^r) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial i a => simp [← C_mul_X_pow_eq_monomial,dilate,mul_pow]

theorem dilate_charpolyRev (c : R) (A : Matrix J J R) :
    dilate c A.charpolyRev = (c • A).charpolyRev := by
  rw [charpolyRev,← AlgHom.coe_toRingHom, RingHom.map_det]
  unfold charpolyRev
  congr 1
  ext1 i j
  by_cases e : i = j <;> simp [dilate,one_apply,e,Matrix.smul_apply] <;> ring

theorem cyclic_charpolyRev (A : Matrix I J R) (B : Matrix J I R) :
    (A * B).charpolyRev = (B * A).charpolyRev := by
  simp only [charpolyRev,Matrix.map_mul]
  rw [← Matrix.smul_mul,← Matrix.mul_smul,det_one_sub_mul_comm]

theorem inverse_charpolyRev [Nontrivial R] (A B : Matrix J J R)
    (ab : A * B = 1) (ba : B * A = 1) :
    IsUnit A.charpolyRev.leadingCoeff ∧
      A.charpolyRev.reverse = C A.charpolyRev.leadingCoeff * B.charpolyRev := by
  have unit : IsUnit (-A).det := (isUnit_iff_isUnit_det _).mp
    (show IsUnit (-A) from ⟨⟨-A,-B,by simp [ab],by simp [ba]⟩,rfl⟩)
  have e : A.charpolyRev = C (-A).det * B.charpoly := by
    rw [RingHom.map_det,charpoly,charpolyRev]
    rw [← det_mul]
    congr 1
    change 1 - (X : R[X]) • C.mapMatrix A =
      C.mapMatrix (-A) * (scalar J X - C.mapMatrix B)
    rw [map_neg,neg_mul,mul_sub,← map_mul,ab,map_one,neg_sub]
    rw [show scalar J (X : R[X]) = (X : R[X]) • (1 : Matrix J J R[X]) by ext1 i j; by_cases h : i = j <;> simp [h,Matrix.smul_apply,one_apply,scalar_apply],Matrix.mul_smul,mul_one]
  rw [e,(charpoly_monic _).leadingCoeff_C_mul]
  refine ⟨unit,?_⟩
  unfold reverse
  rw [natDegree_C_mul_of_isUnit unit,reflect_C_mul,← reverse,reverse_charpoly]

theorem GroupInverse.reverse [IsLocalRing R] {A B : Matrix J J R}
    (h : GroupInverse A B) :
    IsUnit A.charpolyRev.leadingCoeff ∧
      A.charpolyRev.reverse = C A.charpolyRev.leadingCoeff * B.charpolyRev := by
  have ab : A * B * A = A := h.left
  have ba : A * B * B = B := by rw [h.commute,h.right]
  obtain ⟨m,i,q,iq,qi⟩ := JacobsonUnits.fac (A * B) (by rw [← mul_assoc,ab])
  have a : i * (q * A) = A := by rw [← Matrix.mul_assoc,iq,ab]
  have b : i * (q * B) = B := by rw [← Matrix.mul_assoc,iq,ba]
  have t := inverse_charpolyRev (q * A * i) (q * B * i)
    (by rw [Matrix.mul_assoc,← Matrix.mul_assoc i,b,← Matrix.mul_assoc,Matrix.mul_assoc q,← iq,← Matrix.mul_assoc,qi,Matrix.one_mul,qi])
    (by rw [Matrix.mul_assoc,← Matrix.mul_assoc i,a,← Matrix.mul_assoc,Matrix.mul_assoc q,← h.commute,← iq,← Matrix.mul_assoc,qi,Matrix.one_mul,qi])
  rwa [cyclic_charpolyRev (q * A),cyclic_charpolyRev (q * B),a,b] at t

theorem GroupInverse.reversal [IsLocalRing R] {A B : Matrix J J R}
    (h : GroupInverse A B) {c : R} (hc : IsUnit c) {r : ℕ} (hr : 0 < r) :
    let P := expand R r ((c^r) • A).charpolyRev
    IsUnit P.leadingCoeff ∧ dilate c P.reverse = C P.leadingCoeff * expand R r B.charpolyRev := by
  obtain ⟨t,ht⟩ := (hc.pow r).exists_right_inv
  have a : GroupInverse ((c^r) • A) (t • B) := by
    constructor
    · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,ht,one_smul,h.commute,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm t,ht,one_smul]
    · rw [Matrix.smul_mul,Matrix.mul_smul A t B,smul_smul,ht,one_smul,Matrix.mul_smul,h.left]
    · rw [Matrix.smul_mul,Matrix.mul_smul B (c^r) A,smul_smul,mul_comm t,ht,one_smul,Matrix.mul_smul,h.right]
  dsimp only
  rw [leadingCoeff_expand hr,reverse_expand hr,a.reverse.2,dilate_expand,map_mul,
    dilate_charpolyRev,smul_smul,ht,one_smul,map_mul]
  exact ⟨a.reverse.1,by simp [dilate]⟩

theorem reversal_roots {l : ℕ} [Fact l.Prime] (c : PadicAlgClosure₃ l)
    (Y : Multiset (PadicAlgClosure₃ l)) (hy : ∀ y ∈ Y, y ≠ 0) :
    dilate c (pp Y).reverse = C (pp Y).leadingCoeff * pp (Y.map (c / ·)) := by
  induction Y using Multiset.induction_on with
  | empty => simp [pp,reverse,reflect_one]
  | cons a Y ih =>
    have ha := hy a (by simp)
    have ea : (1 - C a * X).natDegree = 1 := by
      rw [natDegree_sub_eq_right_of_natDegree_lt (by simp [ha]),natDegree_C_mul_of_isUnit
        (isUnit_iff_ne_zero.mpr ha),natDegree_X]
    have t : (1 - C a * X).leadingCoeff = -a := by simp [leadingCoeff,ea,coeff_one]
    have e : dilate c (1 - C a * X).reverse = C (-a) * (1 - C (c/a) * X) := by
      rw [reverse,ea,reflect_sub,reflect_one,reflect_C_mul,reflect_one_X]
      have r : a * (c/a) = c := by field_simp
      simp only [dilate,pow_one,mul_one,map_sub,aeval_X,aeval_C,map_neg]
      have er := congrArg C r
      rw [map_mul] at er
      linear_combination -X * er
    have m (a) (Y : Multiset (PadicAlgClosure₃ l)) : pp (a ::ₘ Y) = (1 - C a * X) * pp Y := by
      simp [pp]
    rw [Multiset.map_cons,m,m,reverse_mul_of_domain,map_mul,e,
      ih (fun y h => hy y (Multiset.mem_cons_of_mem h)),leadingCoeff_mul,t,map_mul]
    ring

open Lean in
run_cmd do
  for name in [``reverse_expand,``dilate_expand,``dilate_charpolyRev,``cyclic_charpolyRev,
      ``inverse_charpolyRev,``GroupInverse.reverse,``GroupInverse.reversal,``reversal_roots] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
