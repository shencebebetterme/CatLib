/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:51:14 +08:00
-/
module

public import CatLib.Classification.RankFour.ShortOrdinaryCensus

/-! # Real bounds used by the short ordinary quadratic census -/

@[expose] public section
namespace CatLib.RankFour.ShortOrdinary

/-- The integer square root gives a lower bound within one unit of the
larger real root of the integral dimension polynomial. -/
theorem lowerDimension_bounds {E e : ℝ} {N B : ℕ} (ep : 0<e) (order : e≤E)
    (norm : (N:ℝ)=E*e) (trace : (B:ℝ)=E+e) :
    0≤(lowerDimension N B:ℝ) ∧ (lowerDimension N B:ℝ)≤E ∧ E≤(lowerDimension N B:ℝ)+1 := by
  have nn : 4*N≤B^2 := by
    exact_mod_cast (show (4:ℝ)*N≤(B:ℝ)^2 by rw [trace,norm]; nlinarith only [sq_nonneg (E-e)])
  let s := Nat.sqrt (discriminant B N)
  have rad : (discriminant B N:ℝ)=(E-e)^2 := by
    unfold discriminant
    rw [Nat.cast_sub nn]
    push_cast
    rw [trace,norm]
    ring
  have low : (s:ℝ)^2≤(E-e)^2 := by
    rw [←rad]
    exact_mod_cast Nat.sqrt_le' (discriminant B N)
  have high : (E-e)^2<((s:ℝ)+1)^2 := by
    rw [←rad]
    exact_mod_cast Nat.lt_succ_sqrt' (discriminant B N)
  have sl : (s:ℝ)≤E-e := (sq_le_sq₀ (Nat.cast_nonneg _) (sub_nonneg.mpr order)).mp low
  have sh : E-e<(s:ℝ)+1 := (sq_lt_sq₀ (sub_nonneg.mpr order) (by positivity)).mp high
  have eq : (lowerDimension N B:ℝ)=((B:ℝ)+s)/2 := by simp [lowerDimension,s]
  rw [eq,trace]
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) s],by linarith,by linarith⟩

/-- A lower bound for the true reciprocal excess passes the rational
necessary test whenever the categorical square-twist bound holds. -/
theorem possibleMoment_of_bound {M T N B L : ℕ} {E e u : ℝ}
    (ep : 0<e) (order : e≤E) (norm : (N:ℝ)=E*e) (trace : (B:ℝ)=E+e)
    (lower : (excess M T N B L:ℝ)≤u)
    (moment : E*u≤1+Real.sqrt (3*(E-1))) : possibleMoment M T N B L := by
  let y := lowerDimension N B
  let x := y*excess M T N B L-1
  change x≤0 ∨ x^2≤3*y
  by_cases small : x≤0
  · exact Or.inl small
  right
  have xx : (0:ℝ)<x := by exact_mod_cast lt_of_not_ge small
  have hx : (x:ℝ)=(y:ℝ)*(excess M T N B L:ℝ)-1 := by simp [x]
  have ⟨yp,below,above⟩ := lowerDimension_bounds ep order norm trace
  have nz : 0<(excess M T N B L:ℝ) := by
    by_contra! no
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos yp no))
      (show 0<(y:ℝ)*(excess M T N B L:ℝ) by linarith only [hx,xx])
  have xm : (x:ℝ)≤Real.sqrt (3*(E-1)) := by
    rw [hx]
    have bound := mul_le_mul below lower nz.le (ep.le.trans order)
    linarith only [moment,bound]
  have sq := (sq_le_sq₀ xx.le (Real.sqrt_nonneg _)).mpr xm
  have root : 0≤3*(E-1) := by
    by_contra! neg
    rw [Real.sqrt_eq_zero_of_nonpos neg.le] at xm
    linarith only [xx,xm]
  rw [Real.sq_sqrt root] at sq
  exact_mod_cast (show (x:ℝ)^2≤3*(y:ℝ) by linarith only [sq,above])

/-- Real reconstruction of the signed trace from the two unit traces. -/
theorem reconstruct_trace {D d E e : ℝ} {n z : ℕ}
    (dpos : 0<d) (dlarge : d≤D) (smaller : E<D) (posE : 0<E)
    (norm : D*d=E*e) (nn : (n:ℝ)=D/d+d/D) (zz : (z:ℝ)=E/D+D/E)
    (units : IsSquare (discriminant n 1*discriminant z 1)) :
    (2*(1/D+1/d))*(E+e)=(n+2)*(z:ℝ)-unitRadical n z := by
  have Dpos : 0<D := dpos.trans_le dlarge
  have nlo : 2≤n := by
    have h : 2≤D/d+d/D := by
      field_simp [dpos,Dpos]
      nlinarith only [sq_nonneg (D-d)]
    exact_mod_cast (show (2:ℝ)≤n by rwa [nn])
  have zlo : 2≤z := by
    have h : 2≤E/D+D/E := by
      field_simp [Dpos,posE]
      nlinarith only [sq_nonneg (D-E)]
    exact_mod_cast (show (2:ℝ)≤z by rwa [zz])
  have rad (a : ℕ) (ha : 2≤a) : (discriminant a 1:ℝ)=(a:ℝ)^2-4 := by
    have h : 4*1≤a^2 := by nlinarith
    simp [discriminant,Nat.cast_sub h]
  let x := (D/d-d/D)*(D/E-E/D)
  have xpos : 0≤x := by
    apply mul_nonneg
    · apply sub_nonneg.mpr ((div_le_div_iff₀ Dpos dpos).mpr ?_)
      nlinarith only [sq_le_sq₀ dpos.le Dpos.le |>.mpr dlarge]
    · apply sub_nonneg.mpr ((div_le_div_iff₀ Dpos posE).mpr ?_)
      nlinarith only [sq_le_sq₀ posE.le Dpos.le |>.mpr smaller.le]
  have sq : (unitRadical n z:ℝ)^2=x^2 := by
    obtain ⟨m,hm⟩ := units
    have s : (unitRadical n z)^2=discriminant n 1*discriminant z 1 := by
      simp [unitRadical,hm,←sq]
    rw [←Nat.cast_pow, s,Nat.cast_mul,rad _ nlo,rad _ zlo,nn,zz]
    dsimp only [x]
    field_simp [dpos.ne',Dpos.ne',posE.ne']
    ring
  have root : (unitRadical n z:ℝ)=x := by
    exact le_antisymm ((sq_le_sq₀ (Nat.cast_nonneg _) xpos).mp sq.le)
      ((sq_le_sq₀ xpos (Nat.cast_nonneg _)).mp sq.ge)
  rw [root,nn,zz]
  dsimp [x]
  have he : e=D*d/E := (eq_div_iff posE.ne').mpr (by rw [mul_comm,norm])
  rw [he]
  field_simp [dpos.ne',Dpos.ne',posE.ne']
  ring

end CatLib.RankFour.ShortOrdinary
