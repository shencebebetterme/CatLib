/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:25:53 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrectionTest
public import CatLib.Classification.RankFour.QuarticOrbitPolynomial

/-! # The quartic conjugate correction from the abelian Galois orbit

The invariant partition supplies the pair sum and the square-class test.
The d-number property supplies the coefficient divisibilities. Thus the
arithmetic correction holds directly for any distinct quartic orbit
obeying the norm, trace and least-conjugate bounds of §9.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open Polynomial

private theorem correction_of_integral_pairs (checked : CheckedThrough 41) (P : Coefficients) (z : ℤ)
    {a b c d : ℝ} (roots : P.roots a b c d) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
    (ab : a≠b) (cd : c≠d) (small : a≤1) (trace : P.t≤40)
    (norm : P.h=1 ∨ P.h=4) (cong : P.h=4 → P.t%2=0 ∧ P.s%2=0 ∧ P.k%4=0)
    (noRoot : ∀ n, P.evalInt n≠0) (zval : (z:ℝ)=a*b+c*d)
    (square : (∃ m : ℤ, (m:ℝ)=(a-b)*(c-d)) ∨
      (∃ m : ℤ, (m:ℝ)=(a-b)*(c-d)*(a+b-c-d)) ∧ (∃ n : ℤ, (n:ℝ)=(a-b)*(c-d)*(a*b-c*d))) :
    weight b+weight c+weight d < 17/20 := by
  obtain ⟨zp,zu,zs,su,av,bn,kp,ku,paired,sp,jp,A,B,J⟩ := pair_coordinates P z roots pa pb pc pd zval ab cd
  have constraints : P.pairConstraints z := by
    refine ⟨kp,ku,or_iff_not_imp_left.mpr (fun h => cong (not_ne_iff.mp h)),sp,jp,?_,noRoot 1,noRoot 2,noRoot 4⟩
    rcases square with ⟨m,v⟩ | ⟨⟨m,v⟩,⟨n,w⟩⟩
    · left
      refine ⟨m,?_⟩
      have jm : ((P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h:ℤ):ℝ)=(m:ℝ)*(m:ℝ) := by rw [J,← v,pow_two]
      exact_mod_cast jm
    · right
      split_ifs
      · refine ⟨m,?_⟩
        exact_mod_cast (show (((P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h:ℤ):ℝ)*
          ((P.t^2-4*P.s+4*z:ℤ):ℝ))=(m:ℝ)*(m:ℝ) by rw [J,A,v]; ring)
      · refine ⟨n,?_⟩
        exact_mod_cast (show (((P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h:ℤ):ℝ)*
          ((z^2-4*P.h:ℤ):ℝ))=(n:ℝ)*(n:ℝ) by rw [J,B,w]; ring)
  have tp : 0 ≤ P.t := by
    exact_mod_cast (show 0 ≤ (P.t:ℝ) by rw [roots.1]; positivity)
  have ss : 0 ≤ P.s := by omega
  have hp : 0 ≤ P.h := by omega
  cases P with | mk t s k h =>
    dsimp only at *
    lift t to ℕ using tp
    lift s to ℕ using ss
    lift h to ℕ using hp
    lift z to ℕ using zp
    apply correction_lt_of_check checked t s h z k (by omega) (by omega) _ (by omega) _ _ bn paired constraints roots pa.le small
    · have bnd : 4*z ≤ t^2 := by exact_mod_cast zu
      omega
    · have bnd : 8*s ≤ 3*t^2 := by exact_mod_cast su
      omega
    · have bnd : 4*s ≤ t^2+4*z := by exact_mod_cast av
      omega

/-- Degree-four case of Lemma 9.4 outside the exceptional field, with
integer coefficients, pairing, discriminants and divisibility all derived
from the complex automorphisms of the actual conjugates. -/
theorem correction_of_distinct_orbit_of_check (checked : CheckedThrough 41) (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (transitive : ∀ i j, ∃ σ, ρ σ i=j) (comm : ∀ σ τ, Commute (ρ σ) (ρ τ))
    (α : Fin 4 → ℝ) (int : ∀ i, IsIntegral ℤ (α i:ℂ)) (distinct : Function.Injective α)
    (move : ∀ σ i, σ (α i:ℂ) = (α (ρ σ i):ℂ))
    (ratios : ∀ i j, IsIntegral ℤ ((α i:ℂ)/(α j:ℂ)))
    (pos : ∀ i, 0<α i) (small : α 0≤1) (trace : ∑ i, α i≤40)
    (norm : ∏ i, α i=1 ∨ ∏ i, α i=4) :
    (∑ i : Fin 3, weight (α i.succ)) < 17/20 := by
  obtain ⟨e,e0,⟨z,zval⟩,square⟩ := integral_pair_discriminants ρ transitive comm _ int move
  let β : Fin 4 → ℝ := α ∘ e
  obtain ⟨P,hP⟩ := exists_orbit_coefficients ρ _ int move e
  have roots : P.roots (β 0) (β 1) (β 2) (β 3) := P.realRoots hP
  have sumEq := Equiv.sum_comp e α
  have prodEq := Equiv.prod_comp e α
  have tr : P.t≤40 := by
    exact_mod_cast (show (P.t:ℝ)≤40 by
      rw [roots.1]; simpa [β,Fin.sum_univ_four] using sumEq.trans_le trace)
  have hp : P.h=1 ∨ P.h=4 := by
    rcases norm with h | h
    · left; exact_mod_cast (show (P.h:ℝ)=1 by rw [roots.2.2.2]; simpa [β,Fin.prod_univ_four] using prodEq.trans h)
    · right; exact_mod_cast (show (P.h:ℝ)=4 by rw [roots.2.2.2]; simpa [β,Fin.prod_univ_four] using prodEq.trans h)
  have noRoot (n : ℤ) : P.evalInt n≠0 := by
    intro zero
    have root : aeval (n:ℂ) P.polynomial=0 := by
      have ev : P.polynomial.eval n=0 := by
        simp only [Coefficients.polynomial,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
        change (((n-P.t)*n+P.s)*n-P.k)*n+P.h=0 at zero
        nlinarith only [zero]
      rw [show (n:ℂ) = algebraMap ℤ ℂ n by simp,aeval_algebraMap_apply_eq_algebraMap_eval,ev,map_zero]
    rw [aeval_def,eval₂_eq_eval_map,P.map_polynomial (x:=fun i => (β i:ℂ)) hP,eval_prod,Finset.prod_eq_zero_iff] at root
    obtain ⟨i,_,hi⟩ := root
    have v : (n:ℂ)=(β i:ℂ) := sub_eq_zero.mp (by simpa using hi)
    have same (j : Fin 4) : α j=n := by
      obtain ⟨σ,eq⟩ := transitive (e i) j
      have v' := move σ (e i)
      change σ (β i:ℂ) = _ at v'
      rw [← v, map_intCast,eq] at v'
      exact_mod_cast v'.symm
    exact (by decide : (0:Fin 4)≠1) (distinct ((same 0).trans (same 1).symm))
  have bound := correction_of_integral_pairs checked P z roots (pos _) (pos _) (pos _) (pos _)
    (fun h => (by decide : (0:Fin 4)≠1) (e.injective (distinct h)))
    (fun h => (by decide : (2:Fin 4)≠3) (e.injective (distinct h)))
    (by simpa [β,e0] using small) tr hp
    (fun h => norm_four_congruences P h (fun i => (β i:ℂ)) hP (fun i j => ratios _ _)) noRoot
    (by exact_mod_cast zval) (by
      rcases square with ⟨m,h⟩ | ⟨⟨m,h⟩,⟨n,h'⟩⟩
      · left; exact ⟨m,by exact_mod_cast h⟩
      · right; exact ⟨⟨m,by exact_mod_cast h⟩,⟨n,by exact_mod_cast h'⟩⟩)
  have perm := Equiv.sum_comp e (fun i => weight (α i))
  simp only [Fin.sum_univ_four,e0] at perm
  rw [Fin.sum_univ_three]
  change weight (α 1)+weight (α 2)+weight (α 3)<17/20
  dsimp [β] at bound
  linarith only [perm,bound]

end CatLib.RankFour.QuarticBounds.Outside
