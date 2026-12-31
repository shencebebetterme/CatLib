/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:59:26 +08:00
-/
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.SerreVanishing
import CatLib.FusionCategory.Frobenius.FormalCharts

/-! # Evaluating Čech fractions in the function field -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {w : Fin (n+1) → K} {I J : Finset (Fin (n+1))}

structure Pieces (k : Type) [Field k] [Algebra k K] (w : Fin (n+1) → K) where
  nz : ∀ i, w i ≠ 0
  part : ℤ → Submodule k K
  advance : ∀ j d, ∀ x ∈ part d, w j * x ∈ part (d+1)

namespace Pieces

variable (L : Pieces k w)

abbrev graded : GradedModule k n where
  M := K
  grade := L.part
  xMul j := LinearMap.mulLeft k (w j)
  xMul_mem_grade := L.advance
  xMul_comm := fun _ _ => LinearMap.ext fun _ => mul_left_comm _ _ _

def move (d : ℤ) : Pieces k w where
  nz := L.nz
  part i := L.part (i+d)
  advance j i x h := by rw [add_right_comm]; exact L.advance j _ x h

theorem monMul (a : Fin (n+1) → ℕ) (x : K) :
    L.graded.monMul a x = (mon w a * x : K) := by
  have aux (s : Finset (Fin (n+1))) (y : K) :
      L.graded.monMul (∑ j ∈ s, Pi.single j (a j)) y =
        ((∏ j ∈ s, w j ^ a j) * y : K) := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      rw [Finset.sum_empty,GradedModule.monMul_zero,Finset.prod_empty,one_mul]; rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,GradedModule.monMul_add_apply,
        GradedModule.monMul_single,ih,mul_assoc]
      generalize (∏ j ∈ s, w j ^ a j) * y = z
      generalize a i = m
      induction m with
      | zero => rw [pow_zero,pow_zero,one_mul]; rfl
      | succ m ih =>
        rw [pow_succ',Module.End.mul_apply,ih,pow_succ',mul_assoc]
        rfl
  have h : ∑ j, Pi.single j (a j) = a := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  specialize aux Finset.univ x
  rw [h] at aux
  exact aux

include L in
theorem mon_ne (a : Fin (n+1) → ℕ) : mon w a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (L.nz i)

theorem mon_sum (a b : Fin (n+1) → ℕ) :
    mon w (a+b) = mon w a * mon w b := by simp [mon,pow_add,Finset.prod_mul_distrib]

theorem eq_val (x y : L.graded.Frac I) :
    GradedModule.Frac.Rel L.graded I x y ↔
      (x.num : K) / mon w x.denExp = (y.num : K) / mon w y.denExp := by
  rw [div_eq_div_iff (L.mon_ne _) (L.mon_ne _),mul_comm (x.num : K),mul_comm (y.num : K)]
  constructor
  · rintro ⟨c,_,h⟩
    rw [L.monMul,L.monMul,mon_sum,mon_sum,mul_assoc,mul_assoc] at h
    exact mul_left_cancel₀ (L.mon_ne _) h
  intro h
  refine ⟨0,fun _ _ => rfl,?_⟩
  rw [zero_add,zero_add,L.monMul,L.monMul]
  exact h

def value (I : Finset (Fin (n+1))) : L.graded.sec I →ₗ[k] K where
  toFun := Quotient.lift (fun x : L.graded.Frac I => x.num / mon w x.denExp)
    (fun x y h => (L.eq_val x y).mp h)
  map_add' := by
    refine Quotient.ind₂ fun x y => ?_
    change (L.graded.monMul y.denExp x.num + L.graded.monMul x.denExp y.num) /
      mon w (x.denExp + y.denExp) = x.num / mon w x.denExp + y.num / mon w y.denExp
    rw [L.monMul,L.monMul,mon_sum,div_add_div _ _ (L.mon_ne _) (L.mon_ne _)]
    rw [mul_comm (mon w y.denExp)]
  map_smul' := by
    intro c
    refine Quotient.ind fun x => ?_
    change (c • x.num) / mon w x.denExp = c • (x.num / mon w x.denExp)
    rw [smul_div_assoc]

theorem value_mk (x : L.graded.Frac I) :
    L.value I (GradedModule.sec.mk L.graded I x) = x.num / mon w x.denExp := rfl

theorem injective (I : Finset (Fin (n+1))) : Injective (L.value I) := by
  refine Quotient.ind₂ fun x y h => ?_
  exact (L.graded.sec_mk_eq I).mpr ((L.eq_val x y).mpr h)

theorem value_incl (h : I ⊆ J) (x : L.graded.sec I) :
    L.value J (L.graded.secIncl h x) = L.value I x := by
  induction x using Quotient.ind
  rfl

end Pieces

end CatLib.Frobenius.Gln.Sections
