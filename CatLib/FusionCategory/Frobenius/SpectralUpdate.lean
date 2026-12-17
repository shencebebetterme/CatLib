/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:45:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiTwists
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # Rank-one updates of operators with integral spectra

Factor a monic annihilator of the vector into linear factors. Removing
one factor at a time gives a vector-valued divided difference. Applying
the covector gives a polynomial whose subtraction from the annihilator
introduces only eigenvalues of the perturbed map. Reading off successive
leading coefficients recovers all the moments, including for Jordan blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace Update

def poly (l : List ℂ) : ℂ[X] := (l.map fun x => X - C x).prod

theorem cons (x : ℂ) (l : List ℂ) : poly (x::l) = (X-C x)*poly l := rfl

theorem shape (l : List ℂ) :
    (poly l).coeff l.length = 1 ∧ ∀ j, l.length < j → (poly l).coeff j = 0 := by
  induction l with
  | nil => simp [poly,coeff_one]; omega
  | cons x l ih =>
    rw [cons,List.length_cons,coeff_X_sub_C_mul,ih.1,ih.2 _ (by omega)]
    refine ⟨by simp,?_⟩
    rintro (_|j) hj
    · omega
    rw [coeff_X_sub_C_mul,ih.2 _ (by omega),ih.2 _ (by omega),mul_zero,sub_zero]

theorem root {l : List ℂ} (a : ∀ x ∈ l, IsIntegral ℤ x) (z : ℂ)
    (h : (poly l).eval z = 0) : IsIntegral ℤ z := by
  induction l with
  | nil => simp [poly] at h
  | cons x l ih =>
    rw [cons,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at h
    rcases h with rfl|h
    · exact a _ List.mem_cons_self
    exact ih (fun y hy => a y (List.mem_cons_of_mem _ hy)) h

theorem coeff {l : List ℂ} (a : ∀ x ∈ l, IsIntegral ℤ x) (j : ℕ) :
    IsIntegral ℤ ((poly l).coeff j) := by
  induction l generalizing j with
  | nil =>
    rw [show poly [] = 1 from rfl,coeff_one]
    split <;> first | exact isIntegral_one | exact isIntegral_zero
  | cons x l ih =>
    have rest := ih (fun y hy => a y (List.mem_cons_of_mem _ hy))
    have ix := a x List.mem_cons_self
    rw [cons]
    cases j with
    | zero =>
      rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul]
      exact isIntegral_zero.sub (ix.mul (rest _))
    | succ j =>
      rw [coeff_X_sub_C_mul]
      exact (rest _).sub (ix.mul (rest _))

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : End ℂ V) (f : Dual ℂ V)

def correction : List ℂ → V → ℂ[X]
  | [],_ => 0
  | x::l,u => C (f u) * poly l + correction l (A u - x • u)

theorem low (l : List ℂ) (u : V) (j : ℕ) (le : l.length ≤ j) :
    (correction A f l u).coeff j = 0 := by
  induction l generalizing u with
  | nil => simp [correction]
  | cons x l ih =>
    rw [List.length_cons] at le
    rw [correction,coeff_add,coeff_C_mul,(shape l).2 j le,ih _ (by omega),mul_zero,zero_add]

theorem telescope (l : List ℂ) (u : V) (z : ℂ) : ∃ v : V,
    z • v - A v = (poly l).eval z • u - (aeval A (poly l)) u ∧
    f v = (correction A f l u).eval z := by
  induction l generalizing u with
  | nil => exact ⟨0,by simp [poly],by simp [correction]⟩
  | cons x l ih =>
    obtain ⟨v,h,e⟩ := ih (A u - x • u)
    refine ⟨(poly l).eval z • u + v,?_,?_⟩
    · rw [smul_add,map_add,map_smul,add_sub_add_comm,h,cons,mul_comm (X-C x),
        eval_mul,eval_sub,eval_X,eval_C,map_mul,map_sub (aeval (R := ℂ) A),aeval_X,aeval_C,End.mul_apply,
        LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply,
        mul_smul,sub_smul,smul_sub,smul_sub,smul_comm z]
      abel
    rw [map_add,map_smul,e,correction,eval_add,eval_mul,eval_C,smul_eq_mul,mul_comm]

theorem recover (l : List ℂ) (u : V) (a : ∀ x ∈ l, IsIntegral ℤ x)
    (kill : (aeval A (poly l)) u = 0)
    (h : ∀ j, IsIntegral ℤ ((correction A f l u).coeff j)) :
    ∀ i : ℕ, IsIntegral ℤ (f ((A^i) u)) := by
  induction l generalizing u with
  | nil =>
    have zero : u = 0 := by simpa [poly] using kill
    intro i
    rw [zero,map_zero,map_zero]
    exact isIntegral_zero
  | cons x l ih =>
    have t := h l.length
    rw [correction,coeff_add,coeff_C_mul,(shape l).1,low A f l _ _ le_rfl,mul_one,add_zero] at t
    have rest : ∀ y ∈ l, IsIntegral ℤ y := fun y hy => a y (List.mem_cons_of_mem _ hy)
    rw [cons,mul_comm,map_mul,map_sub,aeval_X,aeval_C,End.mul_apply,LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply] at kill
    have m := ih _ rest kill (fun j => by
      have w := h j
      rw [correction,coeff_add,coeff_C_mul] at w
      simpa using w.sub (t.mul (coeff rest j)))
    intro i
    induction i with
    | zero => simpa using t
    | succ i p =>
      have w := m i
      rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,← End.mul_apply,← pow_succ] at w
      simpa using w.add ((a x List.mem_cons_self).mul p)

theorem integral_of_list (l : List ℂ) (u : V) (a : ∀ x ∈ l, IsIntegral ℤ x)
    (kill : (aeval A (poly l)) u = 0)
    (spec : ∀ z, End.HasEigenvalue (A + f.smulRight u) z → IsIntegral ℤ z)
    (k : ℕ) : IsIntegral ℤ (f ((A^k) u)) := by
  let p := poly l - correction A f l u
  have monic : p.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one l.length
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [show p = poly l - correction A f l u from rfl,coeff_sub,(shape l).2 j hj,low A f l u j hj.le,sub_zero]
    rw [show p = poly l - correction A f l u from rfl,coeff_sub,(shape l).1,low A f l u _ le_rfl,sub_zero]
  have roots (z : ℂ) (hz : p.IsRoot z) : IsIntegral ℤ z := by
    by_cases zero : (poly l).eval z = 0
    · exact root a _ zero
    obtain ⟨v,h,e⟩ := telescope A f l u z
    change (poly l - correction A f l u).eval z = 0 at hz
    rw [eval_sub,sub_eq_zero,← e] at hz
    rw [kill,sub_zero, hz] at h
    apply spec
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,fun eq => zero (by rw [hz,eq,map_zero])⟩
    change A v + f v • u = z • v
    rw [← h,add_sub_cancel]
  apply recover A f l u a kill _ k
  intro j
  have e := isIntegral_coeff_of_factors p (monic.leadingCoeff.symm ▸ isIntegral_one (R := ℤ))
    (IsAlgClosed.splits p) roots j
  have t := (coeff a j).sub e
  unfold p at t
  rwa [coeff_sub,sub_sub_cancel] at t

end Update

theorem integral_update {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : End ℂ V) (u : V) (f : Dual ℂ V)
    (base : ∀ z, A.HasEigenvalue z → IsIntegral ℤ z)
    (spec : ∀ z, End.HasEigenvalue (A + f.smulRight u) z → IsIntegral ℤ z)
    (k : ℕ) : IsIntegral ℤ (f ((A^k) u)) := by
  let l := A.charpoly.roots.toList
  apply Update.integral_of_list A f l u _ _ spec
  · intro x hx
    exact base _ ((A.hasEigenvalue_iff_isRoot_charpoly _).mpr
      ((mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toList.mp hx)))
  have eq : Update.poly l = A.charpoly := by
    apply Eq.trans _ ((IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic).symm
    exact congrArg (fun s : Multiset ℂ => (s.map fun x => X - C x).prod)
      (Multiset.coe_toList A.charpoly.roots)
  rw [eq,A.aeval_self_charpoly,LinearMap.zero_apply]

end CatLib.Frobenius.RankOneUpdate
