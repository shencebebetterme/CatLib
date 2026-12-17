/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:04:43 +08:00
-/
module

public import CatLib.Classification.RankFour.FixedQuadraticFour

/-! # The signed rational codegree ten is incompatible with its norm

After independent sign changes its nonunit quotient row is (2,2).
The other two rows give a norm of the form 5(4m²+5), which is odd.
-/
@[expose] public section
namespace CatLib.RankFour.FixedQuotient
variable {F : Type*} [Field F] [CharZero F]

private theorem ten_normalized {P : FixedQuotient} {x y z w : F}
    (u : P.Character x y) (v : P.Character z w) (diff : x≠z ∨ y≠w)
    (h : P.Character (2:F) 2) (orth : 1+x+y=0) (orth' : 1+z+w=0)
    {n : ℤ} (norm : (2+x^2+y^2)*(2+z^2+w^2)=100*(n:F)) : False := by
  have ab : (P.a:F)+P.b=1 := by linear_combination (-1/2:F)*h.xx
  have sq (i j : F) (c : P.Character i j) (o : 1+i+j=0) :
      i^2=(1-2*(P.b:F))*i+2-P.b := by linear_combination c.xx+i*ab+(P.b:F)*o
  have xx := sq x y u orth
  have zz := sq z w v orth'
  have ne : x≠z := by
    rintro rfl
    exact (diff.resolve_left (fun h => h rfl)) (by linear_combination orth-orth')
  have sum := (mul_eq_zero.mp (show (x-z)*(x+z-(1-2*(P.b:F)))=0 by linear_combination xx-zz)).resolve_left (sub_ne_zero.mpr ne)
  have prod : x*z=(P.b:F)-2 := by linear_combination x*sum-xx
  have dim (i j : F) (c : P.Character i j) (o : 1+i+j=0) :
      2+i^2+j^2=(4-4*(P.b:F))*i+7-2*P.b := by
    linear_combination 2*sq i j c o+(j-i-1)*o
  rw [dim x y u orth,dim z w v orth'] at norm
  have eq : 100*(n:F)=5*(4*((P.b:F)-1)^2+5) := by
    linear_combination -norm+(4-4*(P.b:F))^2*prod+((4-4*(P.b:F))*(7-2*P.b))*sum
  have bad : 100*n=5*(4*(P.b-1)^2+5) := by exact_mod_cast eq
  omega

/-- The other signed character cannot have codegree ten when the norm
of the conjugate dimension pair is divisible by its square. -/
theorem codegree_ten_impossible {P : FixedQuotient} {x y z w : F} {r t n : ℤ}
    (u : P.Character x y) (v : P.Character z w) (h : P.Character (r:F) (t:F))
    (diff : x≠z ∨ y≠w) (uh : x≠r ∨ y≠t) (vh : z≠r ∨ w≠t)
    (codegree : 2+r^2+t^2=10) (norm : (2+x^2+y^2)*(2+z^2+w^2)=100*(n:F)) : False := by
  have bounds (i j : ℤ) (eq : 2+i^2+j^2=10) : -2 ≤ i ∧ i ≤ 2 := by
    constructor <;> by_contra! no
    · nlinarith only [eq,sq_nonneg j,sq_nonneg (i+3),show i≤ -3 by omega]
    · nlinarith only [eq,sq_nonneg j,sq_nonneg (i-3),show 3 ≤ i by omega]
  have ⟨rl,rh⟩ := bounds r t codegree
  have ⟨tl,th⟩ := bounds t r (by linarith only [codegree])
  have signs : (r=2 ∨ r= -2) ∧ (t=2 ∨ t= -2) := by
    interval_cases r <;> interval_cases t <;> norm_num at codegree
    all_goals norm_num
  let a := r/2
  let b := t/2
  have as : a=1 ∨ a= -1 := by dsimp [a];omega
  have bs : b=1 ∨ b= -1 := by dsimp [b];omega
  have r2 : (a:F)*(r:F)=2 := by rcases signs.1 with h|h <;> norm_num [a,h]
  have t2 : (b:F)*(t:F)=2 := by rcases signs.2 with h|h <;> norm_num [b,h]
  have χ := h.gauge as bs
  rw [r2,t2] at χ
  have diff' : (a:F)*x≠a*z ∨ (b:F)*y≠b*w := by
    rcases as with h|h <;> rcases bs with h'|h' <;> simpa [h,h'] using diff
  have xh : (a:F)*x≠2 ∨ (b:F)*y≠2 := by
    have h0 : (a:F)*x≠a*r ∨ (b:F)*y≠b*t := by
      rcases as with h|h <;> rcases bs with h'|h' <;> simpa [h,h'] using uh
    simpa only [r2,t2] using h0
  have zh : (a:F)*z≠2 ∨ (b:F)*w≠2 := by
    have h0 : (a:F)*z≠a*r ∨ (b:F)*w≠b*t := by
      rcases as with h|h <;> rcases bs with h'|h' <;> simpa [h,h'] using vh
    simpa only [r2,t2] using h0
  have U := u.gauge as bs
  have V := v.gauge as bs
  apply ten_normalized U V diff' χ (n:=n)
  · linear_combination (1/2:F)*U.orthogonal _ χ xh
  · linear_combination (1/2:F)*V.orthogonal _ χ zh
  · rcases as with h|h <;> rcases bs with h'|h' <;> simpa [h,h'] using norm

end CatLib.RankFour.FixedQuotient
