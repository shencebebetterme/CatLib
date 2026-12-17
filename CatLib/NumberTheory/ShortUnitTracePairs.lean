/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:00:30 +08:00
-/
module

public import Mathlib.Tactic

/-! # Pairs of traces of units in the same real quadratic field

For two unit traces `n,z`, the discriminants have square product. If
`n ≥ z ≥ 3`, the third trace `m = (nz − √((n²−4)(z²−4)))/2` decreases.
The equation `n²+m²+z²−nmz=4` reconstructs the two possible neighboring
traces. Checking the seeds and closure certifies the bounded list.
-/

@[expose] public section
namespace CatLib.NumberTheory.ShortUnitTraces

def candidates : ℕ → List ℕ
  | 3 => [2,3,7,18,47,123,322,843,2207,5778]
  | 4 => [2,4,14,52,194,724,2702]
  | 5 => [2,5,23,110,527,2525]
  | 6 => [2,6,34,198,1154,6726]
  | 7 => [2,3,7,18,47,123,322,843,2207,5778]
  | 8 => [2,8,62,488,3842]
  | 9 => [2,9,79,702,6239]
  | 10 => [2,10,98,970]
  | 11 => [2,11,119,1298]
  | 12 => [2,12,142,1692]
  | 13 => [2,13,167,2158]
  | 14 => [2,4,14,52,194,724,2702]
  | 15 => [2,15,223,3330]
  | 16 => [2,16,254,4048]
  | 17 => [2,17,287,4862]
  | 18 => [2,3,7,18,47,123,322,843,2207,5778]
  | 19 => [2,19,359,6802]
  | 20 => [2,20,398,7940]
  | 21 => [2,21,439]
  | 22 => [2,22,482]
  | 23 => [2,5,23,110,527,2525]
  | 24 => [2,24,574]
  | 25 => [2,25,623]
  | 26 => [2,26,674]
  | 27 => [2,27,727]
  | 28 => [2,28,782]
  | 29 => [2,29,839]
  | 30 => [2,30,898]
  | 31 => [2,31,959]
  | 32 => [2,32,1022]
  | 33 => [2,33,1087]
  | 34 => [2,6,34,198,1154,6726]
  | 35 => [2,35,1223]
  | 36 => [2,36,1294]
  | 37 => [2,37,1367]
  | 38 => [2,38,1442]
  | 39 => [2,39,1519]
  | 40 => [2,40,1598]
  | 41 => [2,41,1679]
  | 42 => [2,42,1762]
  | 43 => [2,43,1847]
  | 44 => [2,44,1934]
  | 45 => [2,45,2023]
  | 46 => [2,46,2114]
  | 47 => [2,3,7,18,47,123,322,843,2207,5778]
  | 48 => [2,48,2302]
  | 49 => [2,49,2399]
  | 50 => [2,50,2498]
  | 51 => [2,51,2599]
  | 52 => [2,4,14,52,194,724,2702]
  | 53 => [2,53,2807]
  | _ => []

def rad (n z : ℕ) := (n^2-4)*(z^2-4)

private def neighbors (m z : ℕ) : List ℕ :=
  let w := Nat.sqrt (rad m z)
  [(m*z+w)/2,(m*z-w)/2]

private theorem sq_mod_two (a : ℤ) : a^2%2=a%2 := by
  rw [sq,Int.mul_emod]
  have lo : 0≤a%2 := Int.emod_nonneg _ (by decide)
  have hi : a%2<2 := Int.emod_lt_of_pos _ (by decide)
  interval_cases a%2 <;> decide

private theorem lower_trace {n z w : ℤ} (zn : 3≤z) (nz : z≤n) (wp : 0≤w)
    (eq : w^2=(n^2-4)*(z^2-4)) :
    ∃ m : ℤ,2≤m ∧ m<n ∧ n^2+m^2+z^2-n*m*z=4 := by
  have parity : (n*z)^2%2=w^2%2 := by
    have h : (n*z)^2=w^2+2*(2*n^2+2*z^2-8) := by rw [eq];ring
    rw [h];omega
  rw [sq_mod_two,sq_mod_two] at parity
  obtain ⟨m,hm⟩ : (2:ℤ)∣n*z-w := by omega
  have np : 3≤n := zn.trans nz
  have nz4 : 0≤n*z-4 := by nlinarith only [mul_le_mul np zn (by decide : (0:ℤ)≤3) (by omega : (0:ℤ)≤n)]
  have wmax : w≤n*z-4 := (sq_le_sq₀ wp nz4).mp (by rw [eq];nlinarith only [sq_nonneg (n-z)])
  have large : 0<n^2-z-2 := by nlinarith only [sq_nonneg (n-3),np,nz]
  have inc : 0<4*(z-2)*(n^2-z-2) := mul_pos (mul_pos (by decide) (by omega)) large
  have wmin : n*z-2*n<w := (sq_lt_sq₀ (by nlinarith only [mul_nonneg (show 0≤n by omega) (show 0≤z-2 by omega)]) wp).mp
    (by rw [eq];nlinarith only [inc])
  refine ⟨m,by omega,by omega,?_⟩
  have hw : w=n*z-2*m := by linarith only [hm]
  rw [hw] at eq
  nlinarith only [eq]

private theorem predecessor {n z : ℕ} (zn : 3≤z) (nz : z≤n) (unit : IsSquare (rad n z)) :
    ∃ m : ℕ,2≤m ∧ m<n ∧ IsSquare (rad m z) ∧ n∈neighbors m z := by
  obtain ⟨w,hw⟩ := unit
  have bound {a : ℕ} (h : 2≤a) : 4≤a^2 := by nlinarith only [Nat.mul_le_mul h h]
  have z4 := bound (by omega : 2≤z)
  have n4 := bound (by omega : 2≤n)
  have h : (w:ℤ)^2=((n:ℤ)^2-4)*((z:ℤ)^2-4) := by
    have h' : (w:ℤ)^2=((rad n z:ℕ):ℤ) := by exact_mod_cast (show w^2=rad n z by simpa [sq] using hw.symm)
    simpa [rad,Nat.cast_sub z4,Nat.cast_sub n4] using h'
  obtain ⟨v,vp,vn,conic⟩ := lower_trace (by exact_mod_cast zn) (by exact_mod_cast nz) (Int.natCast_nonneg w) h
  let m := v.toNat
  have mvc : (m:ℤ)=v := Int.toNat_of_nonneg (by omega)
  have mp : 2≤m := by exact_mod_cast (mvc ▸ vp : (2:ℤ)≤m)
  have mn : m<n := by exact_mod_cast (mvc ▸ vn : (m:ℤ)<n)
  have m4 := bound mp
  let s := 2*(n:ℤ)-v*z
  have identity : s^2=((m:ℤ)^2-4)*((z:ℤ)^2-4) := by
    dsimp only [s];rw [mvc];linear_combination 4*conic
  have si : (s.natAbs)^2 = rad m z := by
    apply (Nat.cast_injective (R:=ℤ))
    push_cast [rad,Nat.cast_sub m4,Nat.cast_sub z4]
    simpa only [Int.natCast_natAbs,sq_abs] using identity
  have sr : Nat.sqrt (rad m z)=s.natAbs := by rw [←si,Nat.sqrt_eq']
  refine ⟨m,mp,mn,⟨s.natAbs,by simpa [sq] using si.symm⟩,?_⟩
  simp only [neighbors,sr,List.mem_cons,List.not_mem_nil,or_false]
  by_cases pos : 0≤s
  · left
    have v' : (s.natAbs:ℤ)=s := (Int.natCast_natAbs _).trans (abs_of_nonneg pos)
    have h' : m*z+s.natAbs=2*n := by exact_mod_cast (show (m:ℤ)*z+s.natAbs=2*n by rw [v',mvc];dsimp [s];ring)
    omega
  · right
    have v' : (s.natAbs:ℤ)= -s := (Int.natCast_natAbs _).trans (abs_of_neg (lt_of_not_ge pos))
    have h' : m*z=2*n+s.natAbs := by exact_mod_cast (show (m:ℤ)*z=2*n+s.natAbs by rw [v',mvc];dsimp [s];ring)
    omega

private def check : Bool := (List.range 54).all fun z =>
  if 3≤z then ((List.range z).all fun n => if 2≤n ∧ IsSquare (rad n z) then (candidates z).contains n else true) &&
    ((candidates z).all fun m => (neighbors m z).all fun n => if 2≤n ∧ n<8002 then (candidates z).contains n else true)
  else true

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certificate : check=true := by decide +kernel

/-- All admissible pairs of positive unit traces below the quadratic
dimension bounds occur in the list, by descent on the larger trace. -/
theorem mem_candidates {z : ℕ} (lo : 3≤z) (hi : z<54) {n : ℕ} (nl : 2≤n) (nh : n<8002)
    (sq : IsSquare (rad n z)) : n∈candidates z := by
  have h := List.all_eq_true.mp certificate z (List.mem_range.mpr hi)
  rw [ite_eq_left lo,Bool.and_eq_true] at h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<z
    · have ck := List.all_eq_true.mp h.1 n (List.mem_range.mpr small)
      simpa only [ite_eq_left (And.intro nl sq),List.contains_iff_mem] using ck
    obtain ⟨m,ml,mn,ms,mz⟩ := predecessor lo (le_of_not_gt small) sq
    have ck := List.all_eq_true.mp (List.all_eq_true.mp h.2 m (ih m mn ml (mn.trans nh) ms)) n mz
    simpa only [ite_eq_left (And.intro nl nh),List.contains_iff_mem] using ck

end CatLib.NumberTheory.ShortUnitTraces
