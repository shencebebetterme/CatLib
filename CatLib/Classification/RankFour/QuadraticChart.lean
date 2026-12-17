/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:44:41 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticDimensionBound
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

/-! # The six endpoint checks in the quadratic dimension bound

The table in the proof of Theorem 7.12 covers the possible unit-norm
quotients of ordinary and signed dimensions. The checks below use rational
arithmetic throughout, including the lower bounds for square roots.
-/

@[expose] public section
namespace CatLib.RankFour.QuadraticChart

structure Row where
  largeProduct : Bool
  cutoff : ℕ
  p : ℚ
  U : ℚ
  κ : ℚ
  endpoints : List ℕ
  deriving DecidableEq

def lowerValue {K : Type*} [Field K] (large : Bool) (p U t : K) : K :=
  if large then (1-t)^2/(2*(1+t^2))-1/25
  else U + ((p*t)^2+(1-p*t)^2)-1-1/50

/-- The lower bound H(t) on the left side of Lemma 7.11 in a row of the chart. -/
noncomputable def Row.lower (s : Row) (t : ℝ) : ℝ :=
  lowerValue s.largeProduct (s.p : ℝ) (s.U : ℝ) t

private def steps (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b :: bs => (a,b) :: steps b bs

def lastEndpoint (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b :: bs => lastEndpoint b bs

/-- The chart covers t up to this right endpoint. -/
def Row.cap (s : Row) : ℚ := (lastEndpoint 0 s.endpoints : ℚ)/1000

private def Row.sqrtLower (s : Row) : ℚ :=
  let x : ℚ := 10000*s.cutoff*s.κ/s.p
  (Nat.sqrt (x.num.toNat / x.den) : ℚ)/100

private def Row.checked (s : Row) : Bool :=
  decide (0 < s.p ∧ s.p ≤ 1 ∧ 2 ≤ s.sqrtLower ∧ s.sqrtLower^2*s.p ≤ s.cutoff*s.κ) &&
    (steps 0 s.endpoints).all fun (a,b) =>
      let Z := max (s.cutoff*((a:ℚ)/1000)) s.sqrtLower
      let H := lowerValue s.largeProduct s.p s.U ((b:ℚ)/1000)
      decide (b ≤ 400 ∧ 0 < Z*H-3 ∧ 3*(Z-1) < (Z*H-3)^2)

/-- The rational codegree pairs surviving the exclusions in §7.3. -/
def admissible (g j : ℕ) : Bool :=
  decide (3 ≤ g ∧ g ≤ j ∧ g*j < 100) &&
    !([5,8,16].contains g) && !([5,8,16].contains j) &&
    !([(3,4),(3,12),(9,9),(4,4)].contains (g,j)) && (g != 4 || j % 2 == 0)

def rationalPairs : List (ℕ × ℕ) :=
  ((List.range 10).flatMap fun g => (List.range 34).map fun j => (g,j)).filter
    fun (g,j) => admissible g j

def rationalRow (ends : List ℕ) (gj : ℕ × ℕ) : Row :=
  let g : ℚ := gj.1
  let j : ℚ := gj.2
  let p := 1-1/g-1/j
  ⟨false,1000,p,p^2+1/g^2+1/j^2,if gj = (3,3) then 5/2 else 1,ends⟩

/-- All rows in the six lines of the source's rational-interval table. -/
def rows : List Row :=
  [⟨true,1000,1,0,1,[60,190,360,382]⟩] ++
  ([(1/4,19/32),(1/3,1/2),(2/5,11/25),(1/2,7/16),(2/3,23/45),(3/4,19/32)] :
    List (ℚ × ℚ)).map (fun (p,U) => ⟨false,1000,p,U,1,[90,220,340,382]⟩) ++
  [⟨false,1000,3/5,11/25,1,[60,130,230,268]⟩, ⟨false,3000,3/5,11/25,1,[150,340,382]⟩] ++
  rationalPairs.map (rationalRow [46,52,75,140,220,268]) ++
  [(3,15),(3,27),(4,20),(6,6),(7,7)].map (rationalRow [100,240,340,370,382])

theorem rationalPairs_length : rationalPairs.length = 52 := by decide

theorem mem_rationalPairs {g j : ℕ} : (g,j) ∈ rationalPairs ↔ admissible g j = true := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    have hj : 3 ≤ g ∧ g ≤ j ∧ g*j < 100 := by
      simpa only [admissible, Bool.and_eq_true, decide_eq_true_eq] using
        (show decide (3 ≤ g ∧ g ≤ j ∧ g*j < 100) = true from by
          by_contra! no
          simp [admissible, no] at h)
    have h₁ : g < 10 := by
      by_contra! bad
      have := Nat.mul_le_mul bad (bad.trans hj.2.1)
      omega
    have h₂ : j < 34 := by
      have := Nat.mul_le_mul_right j hj.1
      omega
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g,List.mem_range.mpr h₁,
      List.mem_map.mpr ⟨j,List.mem_range.mpr h₂,rfl⟩⟩, h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows_checked : rows.all Row.checked = true := by decide +kernel

private theorem covers (a : ℕ) (bs : List ℕ) {t : ℝ}
    (ha : (a:ℝ)/1000 < t) (ht : t ≤ (lastEndpoint a bs : ℝ)/1000) :
    ∃ I ∈ steps a bs, (I.1:ℝ)/1000 ≤ t ∧ t ≤ (I.2:ℝ)/1000 := by
  induction bs generalizing a with
  | nil => exact False.elim ((not_lt_of_ge ht) ha)
  | cons b rest ih =>
    by_cases near : t ≤ (b:ℝ)/1000
    · exact ⟨(a,b),List.mem_cons_self,ha.le,near⟩
    · obtain ⟨I,hI,lo,hi⟩ := ih b (lt_of_not_ge near) ht
      exact ⟨I,List.mem_cons_of_mem _ hI,lo,hi⟩

private theorem lower_antitone (s : Row) {t v : ℝ} (ht : 0 ≤ t) (htv : t ≤ v)
    (hv : v ≤ 2/5) (hp : 0 ≤ (s.p:ℝ)) (hp' : (s.p:ℝ) ≤ 1) : s.lower v ≤ s.lower t := by
  simp only [Row.lower, lowerValue]
  split
  · apply sub_le_sub_right
    calc
      (1-v)^2/(2*(1+v^2)) ≤ (1-t)^2/(2*(1+v^2)) :=
        div_le_div_of_nonneg_right (sq_le_sq' (by linarith only [ht,htv,hv]) (by linarith only [htv])) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith only [sq_le_sq' (by linarith only [ht,htv] : -v ≤ t) htv])
  · have pv := mul_le_of_le_one_left (ht.trans htv) hp'
    have pt := mul_le_of_le_one_left ht hp'
    have main := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr htv))
      (show 0 ≤ 1-s.p*v-s.p*t by linarith only [hv,pv,pt,htv])
    nlinarith only [main]

theorem decreasing_radical {Z E : ℝ} (z2 : 2 ≤ Z) (ze : Z ≤ E) :
    (3+Real.sqrt (3*(E-1)))/E ≤ (3+Real.sqrt (3*(Z-1)))/Z := by
  have zp : 0 < Z := by linarith only [z2]
  have ep := zp.trans_le ze
  rw [add_div, add_div]
  apply add_le_add (div_le_div_of_nonneg_left (by norm_num) zp ze)
  apply (div_le_div_iff₀ ep zp).mpr
  have eSq := Real.sq_sqrt (show 0 ≤ 3*(E-1) by linarith only [z2,ze])
  have zSq := Real.sq_sqrt (show 0 ≤ 3*(Z-1) by linarith only [z2])
  have ez : 0 ≤ E*Z-E-Z := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr z2) (show 0 ≤ E-1 by linarith only [z2,ze]),z2,ze]
  have squares : (Real.sqrt (3*(E-1))*Z)^2 ≤ (Real.sqrt (3*(Z-1))*E)^2 := by
    rw [mul_pow, mul_pow, eSq, zSq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ze) ez]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp squares

/-- Theorem 7.12's endpoint table. Under the two bounds supplied by Lemma
7.11, none of the sixty-six arithmetic rows can reach its dimension cutoff. -/
theorem row_excludes_dimension (s : Row) (hs : s ∈ rows) (D E t : ℝ)
    (ht : 0 < t) (hcap : t ≤ (s.cap : ℝ)) (hE : t*D ≤ E)
    (hroot : Real.sqrt ((s.cutoff:ℝ)*s.κ/s.p) ≤ E)
    (hm : s.lower t ≤ (3+Real.sqrt (3*(E-1)))/E) : D < s.cutoff := by
  by_contra! large
  have ck := List.all_eq_true.mp rows_checked s hs
  obtain ⟨basic, cells⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨hp,hp',hz,hr⟩ := of_decide_eq_true basic
  have start : ((0:ℕ):ℝ)/1000 < t := by simpa using ht
  have stop : t ≤ (lastEndpoint 0 s.endpoints : ℝ)/1000 := by simpa [Row.cap] using hcap
  obtain ⟨⟨a,b⟩,hab,hat,htb⟩ := covers 0 s.endpoints start stop
  obtain ⟨hb,pos,sq⟩ := of_decide_eq_true (List.all_eq_true.mp cells (a,b) hab)
  let Z : ℝ := max ((s.cutoff:ℝ)*((a:ℝ)/1000)) (s.sqrtLower : ℝ)
  let H := s.lower ((b:ℝ)/1000)
  have hpR : 0 < (s.p:ℝ) := by exact_mod_cast hp
  have lowerRoot : (s.sqrtLower:ℝ) ≤ Real.sqrt ((s.cutoff:ℝ)*s.κ/s.p) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hpR).mpr
    exact_mod_cast hr
  have ze : Z ≤ E := max_le ((mul_le_mul large hat (by positivity) ((Nat.cast_nonneg s.cutoff).trans large)).trans
    (by simpa [mul_comm] using hE)) (lowerRoot.trans hroot)
  have z2 : 2 ≤ Z := (show (2:ℝ) ≤ s.sqrtLower by exact_mod_cast hz).trans (le_max_right ..)
  have hv : (b:ℝ)/1000 ≤ 2/5 := by
    have h : (b:ℝ) ≤ 400 := by exact_mod_cast hb
    linarith
  have lower := lower_antitone s ht.le htb hv hpR.le (by exact_mod_cast hp')
  have realScore : ((lowerValue s.largeProduct s.p s.U ((b:ℚ)/1000) : ℚ) : ℝ) = H := by
    dsimp [H, Row.lower, lowerValue]
    split <;> push_cast <;> rfl
  have realZ : ((max ((s.cutoff:ℚ)*((a:ℚ)/1000)) s.sqrtLower : ℚ) : ℝ) = Z := by
    simp [Z, Rat.cast_max]
  have pos' : 0 < Z*H-3 := by rw [← realZ, ← realScore]; exact_mod_cast pos
  have sq' : 3*(Z-1) < (Z*H-3)^2 := by rw [← realZ, ← realScore]; exact_mod_cast sq
  have bad := (lower.trans hm).trans (decreasing_radical z2 ze)
  have bad' := (le_div_iff₀ (show 0 < Z by linarith)).mp bad
  have radical := Real.sqrt_lt' pos' |>.mpr sq'
  linarith only [radical,bad']

/-- Assemble the unit-norm comparison with the verified interval table. In
the large-product branch the ordinary reciprocal mass satisfies U ≥ F(p)−1/50.
Every other row supplies its displayed values of p and the lower bound U₀. -/
theorem dimension_lt_of_row (s : Row) (hs : s ∈ rows) (D E N L p q t u v : ℝ)
    (hD : 0 < D) (hE : 0 < E) (hN : 0 < N) (hL : 100 ≤ L)
    (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hcap : t ≤ (s.cap:ℝ)) (ratio : t*D = E) (norm : N*(p-1/D) = D)
    (mass : q = t*p+(1-t^2)/E) (signed : v = pairMoment q-2/N-2/L)
    (moment : u+v-1 ≤ (1+Real.sqrt (3*(E-1)))/E)
    (order : (s.κ:ℝ)*N ≤ E^2) (hκ : 0 ≤ (s.κ:ℝ)) (den : p ≤ (s.p:ℝ))
    (ordinary : if s.largeProduct then pairMoment p - 1/50 ≤ u+2/N
      else p = (s.p:ℝ) ∧ s.U ≤ u+2/N) : D < s.cutoff := by
  by_contra! large
  obtain ⟨comparison, bound⟩ := quadratic_unit_norm_comparison D E N L p q t u v
    s.cutoff s.κ hD hE hN hL hp hp' ht ht' ratio norm mass signed moment large hκ order
  have root := (le_max_right ..).trans bound
  have shrink : (s.cutoff:ℝ)*s.κ/s.p ≤ (s.cutoff:ℝ)*s.κ/p :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hκ) hp den
  apply (not_lt_of_ge large) (row_excludes_dimension s hs D E t ht hcap ratio.le
    ((Real.sqrt_le_sqrt shrink).trans root) ?_)
  apply le_trans _ comparison
  simp only [Row.lower, lowerValue]
  split <;> rename_i branch <;> simp only [branch, ite_true] at ordinary
  · have complete : (1-t)^2/(2*(1+t^2)) ≤ pairMoment p+pairMoment (t*p)-1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(1+t^2))).mpr
      unfold pairMoment
      nlinarith only [sq_nonneg (2*(1+t^2)*p-(1+t))]
    linarith only [complete, ordinary]
  · obtain ⟨eq,h⟩ := ordinary
    rw [← eq]
    unfold pairMoment
    rw [mul_comm t p]
    linarith only [h]

end CatLib.RankFour.QuadraticChart
