/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:19:42 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticPairCoordinates
public import CatLib.Classification.RankFour.QuarticPairSquare
public import CatLib.NumberTheory.DNumberNecessity

/-! # Integral coefficients of the quartic ratio orbit

Descent of the four elementary symmetric functions gives the integral orbit
polynomial. Ostrik's criterion gives the trace, second coefficient and
third coefficient congruences required when its norm is four.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open Polynomial

/-- The elementary symmetric functions of four complex numbers. -/
def Coefficients.complexRoots (P : Coefficients) (a b c d : ℂ) : Prop :=
  (P.t:ℂ)=a+b+c+d ∧ (P.s:ℂ)=a*b+a*c+a*d+b*c+b*d+c*d ∧
  (P.k:ℂ)=a*b*c+a*b*d+a*c*d+b*c*d ∧ (P.h:ℂ)=a*b*c*d

theorem Coefficients.realRoots {P : Coefficients} {a b c d : ℝ}
    (h : P.complexRoots a b c d) : P.roots a b c d := by
  obtain ⟨t,s,k,h⟩ := h
  exact ⟨by exact_mod_cast t,by exact_mod_cast s,by exact_mod_cast k,by exact_mod_cast h⟩

private noncomputable def quartic {R : Type*} [CommRing R] (t s k h : R) : R[X] :=
  X^4-C t*X^3+C s*X^2-C k*X+C h

private theorem quartic_coeff {R : Type*} [CommRing R] (t s k h : R) (i : ℕ) :
    (quartic t s k h).coeff i = (if i=4 then 1 else 0)-(if i=3 then t else 0)+
      (if i=2 then s else 0)-(if i=1 then k else 0)+(if i=0 then h else 0) := by
  simp only [quartic,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]

theorem Coefficients.map_polynomial {P : Coefficients} {x : Fin 4 → ℂ}
    (roots : P.complexRoots (x 0) (x 1) (x 2) (x 3)) :
    P.polynomial.map (algebraMap ℤ ℂ) = ∏ i, (X-C (x i)) := by
  obtain ⟨t,s,k,h⟩ := roots
  simp only [Coefficients.polynomial,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Fin.prod_univ_four]
  change X^4-C (P.t:ℂ)*X^3+C (P.s:ℂ)*X^2-C (P.k:ℂ)*X+C (P.h:ℂ)=_
  rw [t,s,k,h]
  simp only [map_add,map_mul]
  ring

/-- The Galois-stable multiset gives a monic integral polynomial, with
the same coefficients after any permutation of its roots. -/
theorem exists_orbit_coefficients (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (x : Fin 4 → ℂ) (int : ∀ i, IsIntegral ℤ (x i))
    (move : ∀ σ i, σ (x i) = x (ρ σ i)) (e : Equiv.Perm (Fin 4)) :
    ∃ P : Coefficients, P.complexRoots (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) := by
  let a := x (e 0); let b := x (e 1); let c := x (e 2); let d := x (e 3)
  let t := a+b+c+d; let s := a*b+a*c+a*d+b*c+b*d+c*d
  let k := a*b*c+a*b*d+a*c*d+b*c*d; let h := a*b*c*d
  let F := ∏ i : Fin 4, (X-C (x (e i)))
  have eq : F=quartic t s k h := by
    simp only [F,Fin.prod_univ_four,quartic,t,s,k,h,a,b,c,d,map_add,map_mul]
    ring
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) (i : ℕ) : σ (F.coeff i)=F.coeff i := by
    have fp : F.map σ.toRingHom = F := by
      simp only [F,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      change (∏ j : Fin 4, (X-C (σ (x (e j)))))=_
      simp only [move]
      exact (Equiv.prod_comp (e.trans (ρ σ)) (fun j => X-C (x j))).trans (Equiv.prod_comp e _).symm
    change σ.toRingHom (F.coeff i) = _
    simpa only [coeff_map] using congrArg (fun p : ℂ[X] => p.coeff i) fp
  have atNat (σ : ℂ ≃ₐ[ℚ] ℂ) (i : ℕ) := fixed σ i
  simp only [eq,quartic_coeff] at atNat
  have ia : IsIntegral ℤ a := int _; have ib : IsIntegral ℤ b := int _
  have ic : IsIntegral ℤ c := int _; have id : IsIntegral ℤ d := int _
  have ti : IsIntegral ℤ t := ((ia.add ib).add ic).add id
  have si : IsIntegral ℤ s := (((((ia.mul ib).add (ia.mul ic)).add (ia.mul id)).add (ib.mul ic)).add (ib.mul id)).add (ic.mul id)
  have ki : IsIntegral ℤ k := ((((ia.mul ib).mul ic).add ((ia.mul ib).mul id)).add ((ia.mul ic).mul id)).add ((ib.mul ic).mul id)
  have hi : IsIntegral ℤ h := ((ia.mul ib).mul ic).mul id
  obtain ⟨T,Tv⟩ := integer_of_fixed_complex ti fun σ => by simpa using atNat σ 3
  obtain ⟨S,Sv⟩ := integer_of_fixed_complex si fun σ => by simpa using atNat σ 2
  obtain ⟨K,Kv⟩ := integer_of_fixed_complex ki fun σ => by simpa using atNat σ 1
  obtain ⟨H,Hv⟩ := integer_of_fixed_complex hi fun σ => by simpa using atNat σ 0
  exact ⟨⟨T,S,K,H⟩,Tv,Sv,Kv,Hv⟩

/-- Ostrik's three divisibilities on the elementary symmetric coefficients,
including quartic polynomials with repeated roots. -/
theorem Coefficients.divisibilities (P : Coefficients) (nonzero : P.h≠0)
    (x : Fin 4 → ℂ) (roots : P.complexRoots (x 0) (x 1) (x 2) (x 3))
    (int : ∀ i j, IsIntegral ℤ (x i/x j)) :
    P.h ∣ P.t^4 ∧ P.h^2 ∣ P.s^4 ∧ P.h^3 ∣ P.k^4 := by
  have mon : P.polynomial.Monic := by
    change (quartic P.t P.s P.k P.h).Monic
    rw [show quartic P.t P.s P.k P.h=X^4+(0-C P.t*X^3+C P.s*X^2-C P.k*X+C P.h) by unfold quartic; ring]
    apply monic_X_pow_add
    compute_degree; norm_num
  have deg : P.polynomial.natDegree=4 := by unfold Coefficients.polynomial; compute_degree!
  have z0 : P.polynomial.coeff 0=P.h := by change (quartic ..).coeff 0=_; simp [quartic_coeff]
  have which {v : ℂ} (r : aeval v P.polynomial=0) : ∃ i, v=x i := by
    rw [aeval_def,eval₂_eq_eval_map,P.map_polynomial roots,eval_prod,Finset.prod_eq_zero_iff] at r
    obtain ⟨i,_,eq⟩ := r
    exact ⟨i,sub_eq_zero.mp (by simpa using eq)⟩
  have dvd (i : ℕ) (hi : i≤4) := coeff_dvd_of_integral_root_ratios mon (z0 ▸ nonzero)
    (fun _ hv _ hw => by obtain ⟨i,rfl⟩ := which hv; obtain ⟨j,rfl⟩ := which hw; exact int i j) i (deg ▸ hi)
  simp only [deg,z0] at dvd
  have T := dvd 1 (by decide); have S := dvd 2 (by decide); have K := dvd 3 (by decide)
  change _ ∣ (quartic P.t P.s P.k P.h).coeff _ ^ 4 at T S K
  norm_num [quartic_coeff,even_two] at T S K
  exact ⟨by simpa only [show (-P.t)^4=P.t^4 by ring,pow_one] using T,S,
    by simpa only [show (-P.k)^4=P.k^4 by ring] using K⟩

/-- The three norm-four congruences appearing in Lemma 9.4. They follow
from the root-ratio formulation of the d-number criterion. -/
theorem norm_four_congruences (P : Coefficients) (norm : P.h=4)
    (x : Fin 4 → ℂ) (roots : P.complexRoots (x 0) (x 1) (x 2) (x 3))
    (int : ∀ i j, IsIntegral ℤ (x i/x j)) :
    P.t%2=0 ∧ P.s%2=0 ∧ P.k%4=0 := by
  obtain ⟨T,S,K⟩ := P.divisibilities (norm ▸ by decide) x roots int
  rw [norm] at T S K
  have table : ∀ r : Fin 64,
      ((4:ℤ) ∣ (r.val:ℤ)^4 → (r.val:ℤ)%2=0) ∧
      ((16:ℤ) ∣ (r.val:ℤ)^4 → (r.val:ℤ)%2=0) ∧
      ((64:ℤ) ∣ (r.val:ℤ)^4 → (r.val:ℤ)%4=0) := by decide +kernel
  have residue (u : ℤ) (n : ℕ) (div : 4^n ∣ u^4) (h : n=1 ∨ n=2 ∨ n=3) :
      u%(if n=3 then 4 else 2)=0 := by
    let r : Fin 64 := ⟨(u%64).toNat,by omega⟩
    have val : (r.val:ℤ)=u%64 := by dsimp [r]; omega
    have row := table r
    rw [val] at row
    have red (m : ℤ) (hm : m ∣ 64) (dv : m ∣ u^4) : m ∣ (u%64)^4 :=
      Int.modEq_zero_iff_dvd.mp ((((Int.mod_modEq u 64).of_dvd hm).pow 4).trans (Int.modEq_zero_iff_dvd.mpr dv))
    rcases h with rfl | rfl | rfl
    · have h := row.1 (red 4 (by decide) (by simpa using div)); change u%2=0; omega
    · have h := row.2.1 (red 16 (by decide) div); change u%2=0; omega
    · have h := row.2.2 (red 64 (by decide) div); change u%4=0; omega
  exact ⟨residue P.t 1 (by simpa using T) (by decide),
    residue P.s 2 S (by decide),residue P.k 3 K (by decide)⟩

end CatLib.RankFour.QuarticBounds.Outside

