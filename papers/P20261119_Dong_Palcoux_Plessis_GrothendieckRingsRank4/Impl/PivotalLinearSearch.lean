/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchCorrectness

/-! # Bounded two-variable linear elimination for the ordinary and pivotal censuses

For a fixed first row the remaining associativity equations give a line in
the (a,h) plane. Enumerating its projection onto the shorter coordinate
interval avoids scanning the entire coefficient box.
-/

@[expose] public section
namespace Papers.Rank4

def intRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi-lo+1).toNat).map (fun (i : ℕ) => lo+(i:ℤ))

theorem mem_intRange {lo hi x : ℤ} : x∈intRange lo hi ↔ lo≤x ∧ x≤hi := by
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    have bound := List.mem_range.mp hn
    change lo ≤ lo + (n : ℤ) ∧ lo + (n : ℤ) ≤ hi
    omega
  · rintro ⟨l,h⟩
    apply List.mem_map.mpr
    refine ⟨(x-lo).toNat,List.mem_range.mpr (by omega),?_⟩
    omega

/-- Solve a linear equation in a closed integer interval. For a nonzero
pivot the quotient has just two scalar bounds to check. -/
def solveInterval (lo hi u r : ℤ) : List ℤ :=
  if u=0 then (if r=0 then intRange lo hi else []) else
    let q := r/u
    if u*q=r ∧ lo≤q ∧ q≤hi then [q] else []

theorem mem_solveInterval {lo hi u r x : ℤ} :
    x∈solveInterval lo hi u r ↔ (lo≤x ∧ x≤hi) ∧ u*x=r := by
  by_cases zero : u=0
  · subst u
    by_cases h : r=0 <;> simp [solveInterval,h,mem_intRange,eq_comm]
  unfold solveInterval
  rw [ite_eq_right zero]
  dsimp only
  constructor
  · split
    · intro hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨‹_ ∧ _ ∧ _›.2,‹_ ∧ _ ∧ _›.1⟩
    · simp
  · rintro ⟨⟨lo,hi⟩,rfl⟩
    simp [Int.mul_ediv_cancel_left _ zero,lo,hi]

/-- Clip the interval of x by the constraints low ≤ c*x ≤ high. -/
def clipLinear (lo hi c low high : ℤ) : List ℤ :=
  if c=0 then (if low≤0 ∧ 0≤high then intRange lo hi else [])
  else
    let p := |c|
    let l := if c>0 then low else -high
    let h := if c>0 then high else -low
    intRange (max lo ((l-1)/p+1)) (min hi (h/p))

private theorem clip_complete {lo hi c low high x : ℤ}
    (a : lo≤x) (b : x≤hi) (l : low≤c*x) (h : c*x≤high) :
    x∈clipLinear lo hi c low high := by
  unfold clipLinear
  split_ifs with zero ok pos
  · exact mem_intRange.mpr ⟨a,b⟩
  · simp [zero] at l h
    exact (ok ⟨l,h⟩).elim
  all_goals apply mem_intRange.mpr
  · rw [abs_of_pos pos]
    refine ⟨max_le a ?_,le_min b ?_⟩
    · have lt : low-1 < x*c := by rw [mul_comm x]; omega
      have t := (Int.ediv_lt_iff_lt_mul pos).mpr lt
      omega
    · exact (Int.le_ediv_iff_mul_le pos).mpr (mul_comm x c ▸ h)
  · have neg : c<0 := by omega
    have pp : 0< -c := by omega
    rw [abs_of_neg neg]
    refine ⟨max_le a ?_,le_min b ?_⟩
    · have lt : -high-1 < x*(-c) := by rw [mul_neg,mul_comm x]; omega
      have t := (Int.ediv_lt_iff_lt_mul pp).mpr lt
      omega
    · apply (Int.le_ediv_iff_mul_le pp).mpr
      rw [mul_neg,mul_comm x]; omega

/-- Solutions of c*x=r+s*y, projected first onto x. -/
def projectedSolutions (c s r xl xh yl yh : ℤ) : List (ℤ × ℤ) := do
  let x ← clipLinear xl xh c (min (r+s*yl) (r+s*yh)) (max (r+s*yl) (r+s*yh))
  if s=0 then
    if c*x=r then return (x,←intRange yl yh) else failure
  else
    let y := (c*x-r)/s
    if yl≤y ∧ y≤yh ∧ s*y=c*x-r then return (x,y) else failure

private theorem projected_complete {c s r xl xh yl yh x y : ℤ}
    (xlo : xl≤x) (xhi : x≤xh) (ylo : yl≤y) (yhi : y≤yh) (eq : c*x=r+s*y) :
    (x,y)∈projectedSolutions c s r xl xh yl yh := by
  have clip : x∈clipLinear xl xh c (min (r+s*yl) (r+s*yh)) (max (r+s*yl) (r+s*yh)) := by
    apply clip_complete xlo xhi
    · rw [eq]
      rcases le_total 0 s with h|h
      · exact (min_le_left ..).trans (add_le_add_right (mul_le_mul_of_nonneg_left ylo h) _)
      · exact (min_le_right ..).trans (add_le_add_right (mul_le_mul_of_nonpos_left yhi h) _)
    · rw [eq]
      rcases le_total 0 s with h|h
      · exact (add_le_add_right (mul_le_mul_of_nonneg_left yhi h) _).trans (le_max_right ..)
      · exact (add_le_add_right (mul_le_mul_of_nonpos_left ylo h) _).trans (le_max_left ..)
  unfold projectedSolutions
  apply List.mem_flatMap.mpr
  refine ⟨x,clip,?_⟩
  by_cases zero : s=0
  · subst s
    simp only [zero_mul,add_zero] at eq
    simp [eq,mem_intRange.mpr ⟨ylo,yhi⟩]
  · have mul : c*x-r=s*y := by omega
    simp [zero,mul,Int.mul_ediv_cancel_left _ zero,ylo,yhi]

/-- Choose the larger absolute coefficient as the divisor in the clipping
step. Both orientations enumerate every solution, including zero pivots. -/
def lineSolutions (c s r xl xh yl yh : ℤ) : List (ℤ × ℤ) :=
  if |s|≤|c| then projectedSolutions c s r xl xh yl yh
  else (projectedSolutions s c (-r) yl yh xl xh).map Prod.swap

theorem lineSolutions_complete {c s r xl xh yl yh x y : ℤ}
    (xlo : xl≤x) (xhi : x≤xh) (ylo : yl≤y) (yhi : y≤yh) (eq : c*x=r+s*y) :
    (x,y)∈lineSolutions c s r xl xh yl yh := by
  unfold lineSolutions
  split
  · exact projected_complete xlo xhi ylo yhi eq
  · exact List.mem_map.mpr ⟨(y,x),projected_complete ylo yhi xlo xhi (by omega),rfl⟩

private theorem clip_bounds {lo hi c low high x : ℤ} (mem : x ∈ clipLinear lo hi c low high) :
    lo ≤ x ∧ x ≤ hi := by
  unfold clipLinear at mem
  split at mem
  · split at mem
    · exact mem_intRange.mp mem
    · simp at mem
  · obtain ⟨l,u⟩ := mem_intRange.mp mem
    exact ⟨(le_max_left _ _).trans l, u.trans (min_le_left _ _)⟩

private theorem projected_bounds {c s r xl xh yl yh x y : ℤ}
    (mem : (x,y) ∈ projectedSolutions c s r xl xh yl yh) :
    (xl ≤ x ∧ x ≤ xh) ∧ (yl ≤ y ∧ y ≤ yh) := by
  unfold projectedSolutions at mem
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp mem
  have xu := clip_bounds hu
  split at mem
  · split at mem
    · simp only [List.bind_eq_flatMap,List.mem_flatMap,List.pure_def,List.mem_singleton,
        Prod.mk.injEq] at mem
      obtain ⟨v,hv,rfl,rfl⟩ := mem
      exact ⟨xu,mem_intRange.mp hv⟩
    · exact False.elim (List.not_mem_nil mem)
  · dsimp only at mem
    split at mem
    next ok =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact ⟨xu,ok.1,ok.2.1⟩
    next => exact False.elim (List.not_mem_nil mem)

/-- A line search never leaves the prescribed rectangle. -/
theorem lineSolutions_bounds {c s r xl xh yl yh x y : ℤ}
    (mem : (x,y) ∈ lineSolutions c s r xl xh yl yh) :
    (xl ≤ x ∧ x ≤ xh) ∧ (yl ≤ y ∧ y ≤ yh) := by
  unfold lineSolutions at mem
  split at mem
  · exact projected_bounds mem
  · obtain ⟨⟨u,v⟩,hu,h⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact (projected_bounds hu).symm

end Papers.Rank4
