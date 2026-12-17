/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:41:30 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicNormalization
public import CatLib.NumberTheory.OstrikDNumber
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Normalized trace and norm from an integral cubic polynomial -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open Polynomial
open scoped Polynomial

private theorem cubic_vieta {x y z a b c : ℝ}
    (xy : x≠y) (yz : y≠z) (xz : x≠z)
    (fx : x^3-a*x^2+b*x-c=0) (fy : y^3-a*y^2+b*y-c=0) (fz : z^3-a*z^2+b*z-c=0) :
    a=x+y+z ∧ b=x*y+y*z+z*x ∧ c=x*y*z := by
  have pair {v w : ℝ} (ne : v≠w)
      (vroot : v^3-a*v^2+b*v-c=0) (wroot : w^3-a*w^2+b*w-c=0) :
      v^2+v*w+w^2-a*(v+w)+b=0 := by
    apply (mul_eq_zero.mp (show (v-w)*(v^2+v*w+w^2-a*(v+w)+b)=0 by
      linear_combination vroot-wroot)).resolve_left (sub_ne_zero.mpr ne)
  have p := pair xy fx fy
  have q := pair yz fy fz
  have tr : a=x+y+z := by
    have mul : (x-z)*(x+y+z-a)=0 := by linear_combination p-q
    linarith only [(mul_eq_zero.mp mul).resolve_left (sub_ne_zero.mpr xz)]
  have lin : b=x*y+y*z+z*x := by rw [tr] at p;linarith only [p]
  exact ⟨tr,lin,by rw [tr,lin] at fx;linarith only [fx]⟩

/-- Three positive, distinct roots of a monic cubic satisfying Ostrik's
divisibilities and the reciprocal and discriminant identities have the
trace and norm of (8.8). The integer coefficients belong to the original
polynomial; no bound on the roots or coefficients is imposed. -/
theorem cubic_normalized_coefficients {p : ℤ[X]} (mon : p.Monic) (deg : p.natDegree=3)
    (criterion : CatLib.OstrikCoefficientCriterion p) (r : ℕ) (rp : 0<r)
    (v : Fin 3 → ℝ) (pos : ∀ i,0<v i) (inj : Function.Injective v)
    (roots : ∀ i,aeval (v i) p=0) (recip : (1:ℝ)/r+∑ i,(v i)⁻¹=1)
    (square : ∃ z : ℤ,(z:ℝ)^2=(r:ℝ)*∏ i,v i) :
    ∃ A s : ℕ,0<A ∧ 0<s ∧ (∑ i,v i)=(r:ℝ)*A ∧ (∏ i,v i)=(r:ℝ)^3*s^2 ∧
      ∀ i,(v i/r)^3-A*(v i/r)^2+((r:ℝ)-1)*s^2*(v i/r)-s^2=0 := by
  let a := -p.coeff 2
  let b := p.coeff 1
  let c := -p.coeff 0
  have rep := p.as_sum_range_C_mul_X_pow' (n:=4) (by omega)
  have lead : p.coeff 3=1 := deg ▸ mon.coeff_natDegree
  have form : p=X^3-C a*X^2+C b*X-C c := by
    conv_lhs => rw [rep]
    simp [a,b,c,Finset.sum_range_succ,lead]
    ring
  have root (i) : (v i)^3-(a:ℝ)*(v i)^2+b*v i-c=0 := by
    have z := roots i
    simpa [form,aeval_X] using z
  obtain ⟨da,db,dc⟩ := cubic_vieta (inj.ne (by decide : (0:Fin 3)≠1))
    (inj.ne (by decide : (1:Fin 3)≠2)) (inj.ne (by decide : (0:Fin 3)≠2)) (root 0) (root 1) (root 2)
  have p0 := pos 0
  have p1 := pos 1
  have p2 := pos 2
  have pa : 0<a := by exact_mod_cast (show 0<(a:ℝ) by rw [da];positivity)
  have pb : 0<b := by exact_mod_cast (show 0<(b:ℝ) by rw [db];positivity)
  have pc : 0<c := by exact_mod_cast (show 0<(c:ℝ) by rw [dc];positivity)
  have rn : (r:ℝ)≠0 := by exact_mod_cast rp.ne'
  have rel : (r:ℤ)*b=((r:ℤ)-1)*c := by
    have t := recip
    rw [Fin.sum_univ_three] at t
    field_simp [(pos 0).ne',(pos 1).ne',(pos 2).ne',rn] at t
    exact_mod_cast (show (r:ℝ)*b=((r:ℝ)-1)*c by rw [db,dc];linarith only [t])
  have cr : (r:ℤ) ∣ c := by
    refine ⟨c-b,?_⟩
    linear_combination rel
  obtain ⟨h,eqc⟩ := cr
  have ph : 0<h := pos_of_mul_pos_right (eqc ▸ pc) (by positivity : (0:ℤ)≤r)
  have eqb : b=((r:ℤ)-1)*h := by
    apply mul_left_cancel₀ (by exact_mod_cast rp.ne' : (r:ℤ)≠0)
    rw [rel,eqc]
    ring
  have ca : c ∣ a^3 := by
    have dv := criterion 1 (by decide) (by omega)
    simpa [a,c,deg,show ∀ w : ℤ,(-w)^3= -w^3 from fun _ => by ring] using dv
  have cb : c^2 ∣ b^3 := by
    have dv := criterion 2 (by decide) (by omega)
    simpa [b,c,deg] using dv
  obtain ⟨z,zsq⟩ := square
  rw [Fin.prod_univ_three,←dc] at zsq
  have zz : z^2=(r:ℤ)*c := by exact_mod_cast zsq
  have ha : (a.toNat:ℤ)=a := Int.toNat_of_nonneg pa.le
  have hh : (h.toNat:ℤ)=h := Int.toNat_of_nonneg ph.le
  have minus : ((r-1:ℕ):ℤ)=(r:ℤ)-1 := by omega
  obtain ⟨A,s,Apos,spos,tr,norm⟩ := cubic_trace_norm_normalization (r:=r) (a:=a.toNat)
    (h:=h.toNat) (z:=z.natAbs) rp (by omega) (by omega)
    (by exact_mod_cast (show (r:ℤ)*(h.toNat:ℤ) ∣ (a.toNat:ℤ)^3 by rwa [ha,hh,←eqc]))
    (by exact_mod_cast (show ((r:ℤ)*(h.toNat:ℤ))^2 ∣ (((r-1:ℕ):ℤ)*(h.toNat:ℤ))^3 by rwa [minus,hh,←eqc,←eqb]))
    (by simpa [Int.natAbs_pow,Int.natAbs_mul,eqc,show h.natAbs=h.toNat by omega] using congrArg Int.natAbs zz)
  have ta : (a:ℝ)=(r:ℝ)*A := by exact_mod_cast (ha.symm.trans (by exact_mod_cast tr))
  have hn : (h:ℝ)=(r:ℝ)^2*s^2 := by
    have nn : (r:ℝ)*(h.toNat:ℝ)=(r:ℝ)^3*s^2 := by exact_mod_cast norm
    have ht : (h.toNat:ℝ)=h := by exact_mod_cast hh
    rw [ht] at nn
    apply mul_left_cancel₀ rn
    linear_combination nn
  have rb : (b:ℝ)=((r:ℝ)-1)*(r:ℝ)^2*s^2 := by
    have rb' : (b:ℝ)=((r:ℝ)-1)*h := by exact_mod_cast eqb
    rw [rb',hn];ring
  have rc : (c:ℝ)=(r:ℝ)^3*s^2 := by
    have rc' : (c:ℝ)=(r:ℝ)*h := by exact_mod_cast eqc
    rw [rc',hn];ring
  refine ⟨A,s,Apos,spos,by rwa [Fin.sum_univ_three,←da],by rwa [Fin.prod_univ_three,←dc],?_⟩
  intro i
  have ri := root i
  rw [ta,rb,rc] at ri
  field_simp
  linear_combination ri

end CatLib.RankFour
