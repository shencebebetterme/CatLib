/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:11:14 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticBiquadratic
public import CatLib.Classification.RankFour.QuarticOrbitPolynomial

/-! # The polynomial test on actual biquadratic conjugates -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Biquadratic
open Outside

set_option maxHeartbeats 800000 in
private theorem scaled_coefficients (v : Coordinates) (P : Coefficients)
    (roots : P.roots (v.conjugate 0) (v.conjugate 1) (v.conjugate 2) (v.conjugate 3)) :
    v.t=P.t ∧ v.coefficients=(256*P.s,-256*P.k,256*P.h) := by
  obtain ⟨t,s,k,h⟩ := roots
  have sq2 : (Real.sqrt 2)^2=2 := by norm_num
  have sq5 : (Real.sqrt 5)^2=5 := by norm_num
  have rad : Real.sqrt 10=Real.sqrt 2*Real.sqrt 5 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have pow4 (x : ℝ) (n : ℝ) (eq : x^2=n) : x^4=n^2 := by rw [← eq]; ring
  norm_num [Coordinates.conjugate,rad] at t s k h
  have scaledS : (v.coefficients.1:ℝ)=256*(P.s:ℝ) := by
    rw [s]; simp only [Coordinates.coefficients,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring_nf
    rw [sq2,sq5]; ring
  have scaledK : (v.coefficients.2.1:ℝ)= -256*(P.k:ℝ) := by
    rw [k]; simp only [Coordinates.coefficients,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg]
    ring_nf
    simp only [sq2,sq5]
    ring
  have scaledH : (v.coefficients.2.2:ℝ)=256*(P.h:ℝ) := by
    rw [h]; simp only [Coordinates.coefficients,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg]
    ring_nf
    simp only [sq2,sq5,pow4 _ _ sq2,pow4 _ _ sq5]
    ring
  have term : (v.t:ℝ)=(P.t:ℝ) := by linarith only [t]
  exact ⟨by exact_mod_cast term,Prod.ext (by exact_mod_cast scaledS)
    (Prod.ext (by exact_mod_cast scaledK) (by exact_mod_cast scaledH))⟩

private theorem coordinate_sizes (v : Coordinates) (pos : ∀ i, 0<v.conjugate i) :
    2*v.b^2<v.t^2 ∧ 5*v.c^2<v.t^2 ∧ 10*v.e^2<v.t^2 := by
  have A := pos 0; have B := pos 1; have C := pos 2; have D := pos 3
  norm_num [Coordinates.conjugate] at A B C D
  have bound (x r M : ℝ) (square : r^2=M) (lo : 0<(v.t:ℝ)-x*r) (hi : 0<(v.t:ℝ)+x*r) :
      M*x^2<(v.t:ℝ)^2 := by
    rw [← square]
    nlinarith only [mul_pos lo hi]
  constructor
  · exact_mod_cast bound v.b (Real.sqrt 2) 2 (by norm_num) (by linarith only [B,D]) (by linarith only [A,C])
  constructor
  · exact_mod_cast bound v.c (Real.sqrt 5) 5 (by norm_num) (by linarith only [C,D]) (by linarith only [A,B])
  · exact_mod_cast bound v.e (Real.sqrt 10) 10 (by norm_num) (by linarith only [B,C]) (by linarith only [A,D])

/-- Positive conjugates of integral square norm with an embedding below
one satisfy every arithmetic filter of the exceptional-field enumeration. -/
theorem polynomialData_of_conjugates (v : Coordinates) (P : Coefficients)
    (roots : P.complexRoots (v.conjugate 0) (v.conjugate 1) (v.conjugate 2) (v.conjugate 3))
    (pos : ∀ i, 0<v.conjugate i) (small : v.conjugate 0<1)
    (h : ℕ) (hp : 0<h) (norm : ∏ i, v.conjugate i=(h:ℝ)^2)
    (quot : ∀ i j, IsIntegral ℤ ((v.conjugate i:ℂ)/(v.conjugate j:ℂ))) : v.polynomialData := by
  have rr := P.realRoots roots
  obtain ⟨tv,coeff⟩ := scaled_coefficients v P rr
  obtain ⟨t,s,k,z⟩ := rr
  rw [Fin.prod_univ_four] at norm
  have H : P.h=(h:ℤ)^2 := by exact_mod_cast z.trans norm
  have one : (1:ℝ)≤(h:ℝ)^2 := by exact_mod_cast (show 1≤h^2 by have : 0<h^2 := pow_pos hp 2; omega)
  have large : ∃ i, 1≤v.conjugate i := by
    by_contra! no
    have product := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ) (f := v.conjugate) (g := fun _ => (1:ℝ))
      (fun i _ => pos i) (fun i _ => no i) Finset.univ_nonempty
    simp only [Fin.prod_univ_four,one_mul] at product
    linarith only [product,norm,one]
  obtain ⟨i,maximal⟩ := large
  have middle : 1<(P.t:ℝ) := by
    fin_cases i <;> change 1≤v.conjugate _ at maximal <;> norm_num at maximal <;> linarith only [t,maximal,pos 0,pos 1,pos 2,pos 3]
  have nonconst : v.b≠0 ∨ v.c≠0 ∨ v.e≠0 := by
    by_contra! zero
    have eq (j : Fin 4) : v.conjugate j=v.conjugate 0 := by
      simp [Coordinates.conjugate,zero.1,zero.2.1,zero.2.2]
    linarith only [small,(eq i) ▸ maximal]
  obtain ⟨ab,ac,ae⟩ := coordinate_sizes v pos
  have p0 := pos 0; have p1 := pos 1; have p2 := pos 2; have p3 := pos 3
  have S : 0<P.s := by exact_mod_cast (show 0<(P.s:ℝ) by rw [s]; positivity)
  have K : 0<P.k := by exact_mod_cast (show 0<(P.k:ℝ) by rw [k]; positivity)
  have nz : 0<P.h := by rw [H]; positivity
  obtain ⟨dt,ds,dk⟩ := P.divisibilities nz.ne' _ roots quot
  have tmin : (1:ℤ)<P.t := by exact_mod_cast middle
  refine ⟨tv ▸ (show 2≤P.t by omega),
    ab,ac,ae,nonconst,?_⟩
  dsimp only
  rw [coeff]
  simp only [Int.mul_ediv_cancel_left _ (by decide : (256:ℤ)≠0),
    show (-256:ℤ)*P.k=256*(-P.k) by ring]
  refine ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..,by positivity,by linarith,by positivity,?_,?_,ds,?_⟩
  · exact ⟨h,by rw [H,sq]⟩
  · exact tv ▸ dt
  · simpa only [show (-P.k)^4=P.k^4 by ring] using dk

end CatLib.RankFour.QuarticBounds.Biquadratic
