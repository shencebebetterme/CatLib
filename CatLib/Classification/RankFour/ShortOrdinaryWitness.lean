/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:03:39 +08:00
-/
module

public import CatLib.NumberTheory.ShortUnitTracePairs

/-! # Finite ordinary complements preceding the signed divisor test

Clearing the denominators in the preliminary twist budget leaves eight
quadruples. The check uses integer arithmetic and the descent certificate
for pairs of quadratic unit traces.
-/

@[expose] public section
namespace CatLib.RankFour.ShortOrdinaryWitness
open CatLib.NumberTheory.ShortUnitTraces

def survivors : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3,843,16,8),(3,843,18,9),(3,843,20,10),(3,843,23,10),(3,843,24,11),
   (19,359,9,6),(21,439,14,8),(23,527,16,8)]

/-- Integer test for the preliminary moment evaluated at complementary
signed product 100. The denominator is `100 M² N²`. -/
def budget (M T N B : ℕ) : Bool :=
  let m : ℤ := M
  let n : ℤ := N
  let b : ℤ := B
  let t : ℤ := T
  let den := 100*m^2*n^2
  let num := 100*(((m-t)^2+t^2)*n^2+((n-b)^2+b^2)*m^2-4*n*m^2-2*m*n^2)-2*m^2*n^2-den
  let Y : ℤ := b+Nat.sqrt (B^2-4*N)
  let X := Y*num-2*den
  decide (X≤0 ∨ X^2≤6*Y*den^2)

theorem budget_of_rat {M T N B : ℕ} (mp : 0<M) (np : 0<N) :
    let p : ℚ := ((M:ℚ)-T)/M
    let q : ℚ := (B:ℚ)/N
    let y : ℚ := ((B:ℚ)+Nat.sqrt (B^2-4*N))/2
    let x := y*(p^2+(1-p)^2+q^2+(1-q)^2-4/N-2/M-2/100-1)-1
    (x≤0 ∨ x^2≤3*y) → budget M T N B := by
  intro p q y x condition
  unfold budget
  rw [decide_eq_true_eq]
  let m : ℚ := M
  let n : ℚ := N
  let b : ℚ := B
  let t : ℚ := T
  let den := 100*m^2*n^2
  let num := 100*(((m-t)^2+t^2)*n^2+((n-b)^2+b^2)*m^2-4*n*m^2-2*m*n^2)-2*m^2*n^2-den
  let Y : ℚ := b+Nat.sqrt (B^2-4*N)
  let X := Y*num-2*den
  have mpos : 0<m := by dsimp only [m];exact_mod_cast mp
  have npos : 0<n := by dsimp only [n];exact_mod_cast np
  have pos : 0<den := by dsimp only [den];positivity
  have eq : X=2*den*x := by
    dsimp only [X,den,num,x,y,p,q,Y,m,n,b,t]
    field_simp [show (M:ℚ)≠0 by exact_mod_cast mp.ne',show (N:ℚ)≠0 by exact_mod_cast np.ne']
    ring
  rcases condition with h|h
  · left
    have nonpos : X≤0 := eq ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    dsimp only [X,den,num,Y,m,n,b,t] at nonpos
    exact_mod_cast nonpos
  · right
    have hi : X^2≤6*Y*den^2 := by
      rw [eq,mul_pow]
      have ey : Y=2*y := by dsimp only [Y,y,b];ring
      rw [ey]
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg den)]
    dsimp only [X,den,num,Y,m,n,b,t] at hi
    exact_mod_cast hi

def row (z n M a : ℕ) : Bool :=
  if a=0 ∨ M≤a then true else
  let T := M-a
  let A := M^2*(n+2)
  let S := M*((n+2)*z-Nat.sqrt (rad n z))
  if A%(a^2)=0 ∧ S%(2*a)=0 then
    let N := A/(a^2)
    let B := S/(2*a)
    if 4*M≤T^2 ∧ 4*N≤B^2 ∧ budget M T N B then survivors.contains (z,n,M,T) else true
  else true

def checkedPair (z n : ℕ) : Bool :=
  (List.range 100).all fun M =>
    (List.range (min M (M*(n+2)/1000)+1)).all fun a => row z n M a

/-- A checked pair of unit traces restricts every ordinary quadruple
satisfying the exact norm, trace and moment conditions to the eight rows. -/
theorem survivor_of_checked {z n M T N B : ℕ} (checked : checkedPair z n=true)
    (small : M<100) (tpos : 0<T) (tm : T<M) (discr : 4*M≤T^2)
    (large : 1000*(M-T)≤M*(n+2)) (norm : N*(M-T)^2=M^2*(n+2))
    (trace : B*(2*(M-T))=M*((n+2)*z-Nat.sqrt (rad n z)))
    (d : 4*N≤B^2) (b : budget M T N B=true) : (z,n,M,T)∈survivors := by
  let a := M-T
  have lim : a≤M*(n+2)/1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [mul_comm a 1000] using large)
  have v := List.all_eq_true.mp (List.all_eq_true.mp checked M (List.mem_range.mpr small)) a
    (List.mem_range.mpr (Nat.lt_succ_of_le (le_min (Nat.sub_le ..) lim)))
  have pos : 0<a := Nat.sub_pos_of_lt tm
  have finish : M-a=T := by dsimp only [a];omega
  have bn : M^2*(n+2)%(a^2)=0 := by change _%( (M-T)^2)=0;rw [←norm,Nat.mul_mod_left]
  have bt : M*((n+2)*z-Nat.sqrt (rad n z))%(2*a)=0 := by change _%(2*(M-T))=0;rw [←trace,Nat.mul_mod_left]
  have rn : M^2*(n+2)/(a^2)=N := by rw [←norm];exact Nat.mul_div_cancel _ (pow_pos pos _)
  have rt : M*((n+2)*z-Nat.sqrt (rad n z))/(2*a)=B := by rw [←trace];exact Nat.mul_div_cancel _ (by omega)
  have less : a<M := by dsimp [a];omega
  simpa only [row,show ¬(a=0 ∨ M≤a) by omega,ite_false,bn,bt,and_self,ite_true,finish,rn,rt,discr,d,b,
    Bool.true_eq,List.contains_iff_mem] using v

end CatLib.RankFour.ShortOrdinaryWitness
