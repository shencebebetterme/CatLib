/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:50:14 +08:00
-/
module

public import CatLib.Classification.RankFour.ShortOrdinaryChecked
public import Mathlib.Tactic

/-! # Short ordinary quadratic complements of unit norm

Write M,T for the product and sum of the ordinary complementary roots,
N for the common dimension norm and B for the signed dimension trace.
The unit traces n = D/D' + D'/D and z = E/D + D/E determine N and B
once the ordinary reciprocal mass p = (M−T)/M is fixed. The final search
uses the signed complementary product L, its trace, and the twist budget.
-/

@[expose] public section
namespace CatLib.RankFour.ShortOrdinary

def discriminant (tr norm : ℕ) := tr^2-4*norm

def unitRadical (n z : ℕ) := Nat.sqrt (discriminant n 1 * discriminant z 1)

def valueNorm (M T n : ℕ) := M^2*(n+2)/(M-T)^2

def valueTrace (M T n z : ℕ) := M*((n+2)*z-unitRadical n z)/(2*(M-T))

def complementTrace (N B L : ℕ) := (N-B)*L/N

/-- The reciprocal second moments minus one, evaluated at integer data. -/
def excess (M T N B L : ℕ) : ℚ :=
  let p : ℚ := ((M:ℚ)-T)/M
  let q : ℚ := (B:ℚ)/N
  p^2+(1-p)^2+q^2+(1-q)^2-4/N-2/M-2/L-1

/-- A rational lower bound for the larger signed dimension. -/
def lowerDimension (N B : ℕ) : ℚ := ((B:ℚ)+Nat.sqrt (discriminant B N))/2

def possibleMoment (M T N B L : ℕ) : Prop :=
  let y := lowerDimension N B
  let x := y*excess M T N B L-1
  x ≤ 0 ∨ x^2 ≤ 3*y

instance (M T N B L : ℕ) : Decidable (possibleMoment M T N B L) := by
  unfold possibleMoment
  infer_instance

private def signedRow (M T N B L z : ℕ) : Bool :=
  let H := complementTrace N B L
  let s := discriminant H L * discriminant z 1
  decide (100≤L ∧ L∣N ∧ H*N=(N-B)*L ∧ 4*L≤H^2 ∧ L∣H^2 ∧
    (Nat.sqrt s)^2=s ∧ possibleMoment M T N B L)

private def signedTests (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (z,n,M,T) := r
  let N := valueNorm M T n
  let B := valueTrace M T n z
  (List.range (N+1)).all fun L => !signedRow M T N B L z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem signedCertificate : ShortOrdinaryWitness.survivors.all signedTests = true := by
  decide +kernel

/-- Exact exhaustion of short ordinary complements using both sectors. -/
theorem exclude {M T n z N B L H : ℕ}
    (Mz : M<100) (Tz : 0<T) (TM : T<M) (ordDisc : 4*M≤T^2)
    (nlo : 3≤n) (nhi : n<8002) (zlo : 3≤z) (zhi : z<54)
    (units : IsSquare (discriminant n 1 * discriminant z 1))
    (high : 1000*(M-T)≤M*(n+2))
    (norm : N*(M-T)^2=M^2*(n+2))
    (trace : B*(2*(M-T))=M*((n+2)*z-unitRadical n z))
    (signedDisc : 4*N≤B^2) (preliminary : possibleMoment M T N B 100)
    (large : 100≤L) (bounded : L≤N) (divides : L∣N) (sum : H*N=(N-B)*L)
    (disc : 4*L≤H^2) (ostrik : L∣H^2)
    (joint : IsSquare (discriminant H L * discriminant z 1))
    (budget : possibleMoment M T N B L) : False := by
  have square {v : ℕ} (hv : IsSquare v) : (Nat.sqrt v)^2=v := by
    obtain ⟨a,rfl⟩ := hv
    simp [←sq]
  have nk : valueNorm M T n = N := by
    unfold valueNorm
    rw [←norm,Nat.mul_div_cancel _ (pow_pos (Nat.sub_pos_of_lt TM) 2)]
  have bk : valueTrace M T n z = B := by
    unfold valueTrace
    rw [←trace,Nat.mul_div_cancel _ (by omega : 0<2*(M-T))]
  have hk : complementTrace N B L = H := by
    unfold complementTrace
    rw [←sum,Nat.mul_div_cancel _ (by omega : 0<N)]

  have member := CatLib.NumberTheory.ShortUnitTraces.mem_candidates zlo zhi (show 2≤n by omega) nhi units
  have checked := ShortOrdinaryWitness.checked z n zhi member
  have pre := ShortOrdinaryWitness.budget_of_rat (M:=M) (T:=T) (N:=N) (B:=B)
    (by omega) (by omega) preliminary
  have ordinary := ShortOrdinaryWitness.survivor_of_checked checked Mz Tz TM ordDisc
    high norm trace signedDisc pre
  have hs : signedRow M T N B L z = true := by
    simp [signedRow,hk,large,divides,sum,disc,ostrik,square joint,budget]
  have row := List.all_eq_true.mp signedCertificate _ ordinary
  change (List.range (valueNorm M T n+1)).all
    (fun l => !signedRow M T (valueNorm M T n) (valueTrace M T n z) l z)=true at row
  rw [nk,bk] at row
  have no := List.all_eq_true.mp row L (List.mem_range.mpr (by omega))
  simp [hs] at no

end CatLib.RankFour.ShortOrdinary
