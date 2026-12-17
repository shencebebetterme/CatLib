/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:51:02 +08:00
-/
module

public import CatLib.Classification.RankFour.FixedQuotient

/-! # The signed rational codegree four is incompatible with its norm -/

@[expose] public section
namespace CatLib.RankFour.FixedQuotient
variable {F : Type*} [Field F] [CharZero F]

/-- Choosing opposite lifts independently on the two noninvertible coordinates. -/
def gauge (P : FixedQuotient) (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) : FixedQuotient :=
  ⟨s*P.a,t*P.b,s*P.c,t*P.d,by
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simpa using P.assoc⟩

omit [CharZero F] in
theorem Character.gauge {P : FixedQuotient} {x y : F} (h : P.Character x y) {s t : ℤ}
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    (P.gauge s t hs ht).Character ((s:F)*x) ((t:F)*y) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> constructor <;> simp [FixedQuotient.gauge] <;>
    first | linear_combination h.xx | linear_combination h.yy | linear_combination h.xy | linear_combination -h.xy

private theorem four_normalized {P : FixedQuotient} {x y z w : F}
    (u : P.Character x y) (v : P.Character z w) (diff : x≠z ∨ y≠w)
    (h : P.Character (1:F) (-1)) (orth : 2+x-y=0) (orth' : 2+z-w=0)
    {n : ℤ} (norm : (2+x^2+y^2)*(2+z^2+w^2) = 16*(n:F)) : False := by
  have b := h.xx
  have c := h.xy
  have d := h.yy
  norm_num at b c d
  have hx : x^2 = (2*(P.b:F)-1)*x+2*P.b+2 := by
    linear_combination u.xx - x*b - (P.b:F)*orth
  have hz : z^2 = (2*(P.b:F)-1)*z+2*P.b+2 := by
    linear_combination v.xx - z*b - (P.b:F)*orth'
  have ne : x ≠ z := by
    rintro rfl
    exact (diff.resolve_left (fun not => not rfl)) (by linear_combination orth'-orth)
  have pair := (mul_eq_zero.mp (show (x-z)*(x+z-(2*(P.b:F)-1))=0 by
    linear_combination hx-hz)).resolve_left (sub_ne_zero.mpr ne)
  have sum : x+z = 2*(P.b:F)-1 := by linear_combination pair
  have prod : x*z = -(2*(P.b:F)+2) := by linear_combination x*sum-hx
  have dim (a f : F) (sq : a^2=(2*(P.b:F)-1)*a+2*P.b+2) (eq : 2+a-f=0) :
      2+a^2+f^2=(4*(P.b:F)+2)*a+4*P.b+10 := by linear_combination 2*sq-(f+a+2)*eq
  rw [dim x y hx orth,dim z w hz orth'] at norm
  have eq : 2*(n:F) = 4*(P.b:F)^2+4*P.b+9 := by
    linear_combination (-(1/8:F))*norm+
      ((4*(P.b:F)+2)^2/8)*prod+((4*(P.b:F)+2)*(4*P.b+10)/8)*sum
  have bad : 2*n=4*P.b^2+4*P.b+9 := by exact_mod_cast eq
  omega

/-- The norm of the signed dimension cannot be divisible by sixteen if the
second rational row has codegree four. This works for all choices of signs. -/
theorem codegree_four_impossible {P : FixedQuotient} {x y z w : F} {r t n : ℤ}
    (u : P.Character x y) (v : P.Character z w) (h : P.Character (r:F) (t:F))
    (diff : x≠z ∨ y≠w) (uh : x≠r ∨ y≠t) (vh : z≠r ∨ w≠t)
    (codegree : 2+r^2+t^2=4)
    (norm : (2+x^2+y^2)*(2+z^2+w^2) = 16*(n:F)) : False := by
  have rsq : r=1 ∨ r= -1 := by
    have ⟨lo,hi⟩ : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg t]
    have ⟨lo',hi'⟩ : -1 ≤ t ∧ t ≤ 1 := by constructor <;> nlinarith [sq_nonneg r]
    interval_cases r <;> interval_cases t <;> omega
  have tsq : t=1 ∨ t= -1 := by
    apply sq_eq_one_iff.mp
    rcases rsq with rfl|rfl <;> nlinarith only [codegree]
  have orth := u.orthogonal P h uh
  have orth' := v.orthogonal P h vh
  have neg : -t=1 ∨ -t= -1 := by omega
  have cr : (r:F)*(r:F) = 1 := by rcases rsq with rfl|rfl <;> norm_num
  have ct : ((-t:ℤ):F)*(t:F) = -1 := by rcases tsq with rfl|rfl <;> norm_num
  have rational := h.gauge rsq neg
  rw [cr,ct] at rational
  refine four_normalized (u.gauge rsq neg) (v.gauge rsq neg) ?_ rational ?_ ?_ (n := n) ?_
  · rcases rsq with rfl|rfl <;> rcases tsq with rfl|rfl <;> simpa using diff
  · push_cast; linear_combination orth
  · push_cast; linear_combination orth'
  · rcases rsq with rfl|rfl <;> rcases tsq with rfl|rfl <;> simpa using norm
end CatLib.RankFour.FixedQuotient
