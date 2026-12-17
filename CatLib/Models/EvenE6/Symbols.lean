/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-! # The recoupling tables of even E₆

The labels are the tensor unit, the order-two object and the noninvertible
object. The last appears twice in its own square. The entries come from
Hagge and Hong, *Some non-braided fusion categories of rank three*,
Appendix A, in their order of intermediate channels. Their matrices act
on maps to a simple. Transposing them gives the matrices on the inclusions
of simples used here.
-/

@[expose] public section
open scoped BigOperators
namespace CatLib.EvenE6

abbrev Label := Fin 3

/-- Multiplicities for the ordered basis (1, y, x). -/
def multiplicity (a b c : Label) : ℕ :=
  if a = 0 then if b = c then 1 else 0
  else if b = 0 then if a = c then 1 else 0
  else if a = 1 ∧ b = 1 then if c = 0 then 1 else 0
  else if a = 2 ∧ b = 2 then if c = 2 then 2 else 1
  else if c = 2 then 1 else 0

/-- Integer coefficients on the basis 1, √3, i, i√3. -/
abbrev Coeff := ℤ × ℤ × ℤ × ℤ

namespace Coeff

def times (x y : Coeff) : Coeff :=
  let (a,b,c,d) := x
  let (u,v,w,z) := y
  (a*u+3*b*v-c*w-3*d*z, a*v+b*u-c*z-d*w,
    a*w+3*b*z+c*u+3*d*v, a*z+b*w+c*v+d*u)

def conjugate (x : Coeff) : Coeff :=
  let (a,b,c,d) := x
  (a,b,-c,-d)

noncomputable def value (x : Coeff) : ℂ :=
  let (a,b,c,d) := x
  a + b * (Real.sqrt 3 : ℝ) + (c + d * (Real.sqrt 3 : ℝ)) * Complex.I

theorem value_add (x y : Coeff) : value (x+y) = value x + value y := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨u,v,w,z⟩
  simp [value]; ring

@[simp] theorem value_zero : value 0 = 0 := by simp [value]

theorem value_times (x y : Coeff) : value (times x y) = value x * value y := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨u,v,w,z⟩
  have sq : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [value, times, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination (-(b:ℂ)*v+(d:ℂ)*z - ((b:ℂ)*z+(d:ℂ)*v)*Complex.I) * sq -
    ((c:ℂ) + (d:ℂ)*(Real.sqrt 3 : ℝ)) * ((w:ℂ)+(z:ℂ)*(Real.sqrt 3 : ℝ)) * Complex.I_sq

/-- A short finite sum used to check the sparse multiplicity paths. -/
def sum : ℕ → (ℕ → Coeff) → Coeff
  | 0, _ => 0
  | n+1, f => sum n f + f n

theorem value_sum (n : ℕ) (f : ℕ → Coeff) : value (sum n f) = ∑ j : Fin n, value (f j) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, value_add, ih, Fin.sum_univ_castSucc]; rfl
end Coeff

def eight : Coeff := (8,0,0,0)
def eightI : Coeff := (0,0,8,0)
def phase : Coeff := (2,-2,2,2)

/-- The six channels pass through 1, y, x₁₁, x₁₂, x₂₁, x₂₂. -/
def channelIndex (v : Label) (i j : ℕ) : ℕ :=
  if v = 2 then 2+2*i+j else v.val

def row (j : ℕ) (a b c d e f : Coeff) : Coeff :=
  match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0

/-- Eight times the 6-by-6 matrix of Appendix A, in its printed order. -/
def six (i j : ℕ) : Coeff :=
  let p : Coeff := (-4,4,0,0)
  let u : Coeff := (-3,1,1,-1)
  let w : Coeff := (-1,1,-3,1)
  let g : Coeff := (4,-2,-2,0)
  let z : Coeff := (0,-2,2,0)
  let y : Coeff := (2,0,4,-2)
  let v : Coeff := (2,0,0,2)
  match i with
  | 0 => row j p p u w w u
  | 1 => row j p (-p) u w (-w) (-u)
  | 2 => row j eight eight g z y v
  | 3 => row j eight eight v y z g
  | 4 => row j eight (-eight) g z (-y) (-v)
  | 5 => row j (-eight) eight (-v) (-y) z g
  | _ => 0

/-- Eight times the recoupling coefficient from the left path x,i,j
to the right path y,k,l. Only admissible slots are used. -/
def numerator (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : Coeff :=
  let s := i+j
  let r := k+l
  let δ := if s=r then eight else 0
  if a=0 ∨ b=0 ∨ c=0 then δ
  else if a=2 ∧ b=2 ∧ c=2 then
    if t=2 then six (channelIndex y k l) (channelIndex x i j)
    else
      let ip := Coeff.times (0,0,1,0) phase
      if t=0 then if s=0 then phase else if r=0 then ip else -ip
      else if s=1 then phase else if r=0 then ip else -ip
  else if a=2 ∧ b=1 ∧ c=2 then
    if t=1 then -eight else if t=2 ∧ s=1 then -δ else δ
  else if a=1 ∧ b=2 ∧ c=1 then -eight
  else if a=2 ∧ b=2 ∧ c=1 ∧ t=2 then
    if s=r then 0 else if r=0 then eightI else -eightI
  else if a=1 ∧ b=2 ∧ c=2 ∧ t=2 then if s=r then 0 else eight
  else δ

/-- The reverse recoupling. The two kinds of paths in the 6-by-6 block
have different squared norms in the published gauge. -/
def inverseNumerator (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : Coeff :=
  let v := Coeff.conjugate (numerator a b c t x i j y k l)
  if a=2 ∧ b=2 ∧ c=2 ∧ t=2 then
    if x ≠ 2 ∧ y=2 then if v.1=8 then (-2,2,0,0) else (2,-2,0,0)
    else if x=2 ∧ y≠2 then Coeff.times (2,2,0,0) v else v
  else v

noncomputable def F (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : ℂ :=
  Coeff.value (numerator a b c t x i j y k l) / 8

noncomputable def G (a b c t x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : ℂ :=
  Coeff.value (inverseNumerator a b c t x i j y k l) / 8

end CatLib.EvenE6
