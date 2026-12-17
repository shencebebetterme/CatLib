/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:59:07 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticDimensionBound
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Data.Rat.Cast.Order

/-! # Conjugate estimate in the exceptional biquadratic field

The second arithmetic enumeration of rank-four Lemma 9.4 writes every
conjugate in the basis 1, √2, √5, √10. Rational enclosures of the three
radicals suffice to verify the required strict bound 41/10.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Biquadratic

/-- Integer coordinates of four times the algebraic integer, in the radical basis. -/
structure Coordinates where
  t : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  deriving DecidableEq

/-- Coefficients of 256 times the monic polynomial of the four conjugates
in degrees two, one and zero. Its cubic coefficient is −256t. -/
def Coordinates.coefficients (v : Coordinates) : ℤ × ℤ × ℤ :=
  let A := v.t^2+5*v.c^2-2*v.b^2-10*v.e^2
  let B := -2*v.c*v.t+4*v.b*v.e
  (64*v.t^2+32*A-320*v.c^2, -16*v.t*A-80*v.c*B, A^2-5*B^2)

/-- Positivity, integral polynomial coefficients, square norm and the d-number divisibilities. -/
def Coordinates.polynomialData (v : Coordinates) : Prop :=
  2 ≤ v.t ∧
  2*v.b^2 < v.t^2 ∧ 5*v.c^2 < v.t^2 ∧ 10*v.e^2 < v.t^2 ∧
  (v.b ≠ 0 ∨ v.c ≠ 0 ∨ v.e ≠ 0) ∧
  let (s,k,h) := v.coefficients
  256 ∣ s ∧ 256 ∣ k ∧ 256 ∣ h ∧ 0 < s ∧ k < 0 ∧ 0 < h ∧
  let N := h/256
  IsSquare N ∧ N ∣ v.t^4 ∧ N^2 ∣ (s/256)^4 ∧ N^3 ∣ (k/256)^4

instance (v : Coordinates) : Decidable v.polynomialData := by
  unfold Coordinates.polynomialData
  dsimp only
  infer_instance

/-- The integral-basis congruences in the coordinates used in the paper. -/
def Coordinates.integralData (v : Coordinates) : Prop :=
  v.t % 2 = 0 ∧ v.c % 2 = 0 ∧ v.e % 2 = 0 ∧ (v.t-v.c)%4 = 0 ∧ (v.b-v.e)%4 = 0 ∧ v.polynomialData

instance (v : Coordinates) : Decidable v.integralData := inferInstanceAs (Decidable (_ ∧ _))

/-- The integral-basis conditions together with the trace cutoff of Lemma 9.3. -/
def Coordinates.admissible (v : Coordinates) : Prop := v.t ≤ 16 ∧ v.integralData

instance (v : Coordinates) : Decidable v.admissible := inferInstanceAs (Decidable (_ ∧ _))

/-- The four embeddings, with the identity embedding first. -/
noncomputable def Coordinates.conjugate (v : Coordinates) (i : Fin 4) : ℝ :=
  let k₂ := if i=0 ∨ i=2 then v.b else -v.b
  let k₅ := if i=0 ∨ i=1 then v.c else -v.c
  let k₁₀ := if i=0 ∨ i=3 then v.e else -v.e
  (v.t + (k₂:ℝ)*Real.sqrt 2 + (k₅:ℝ)*Real.sqrt 5 + (k₁₀:ℝ)*Real.sqrt 10)/4

/-- Summation over the four sign choices recovers the integer trace. -/
theorem Coordinates.trace (v : Coordinates) : (v.t : ℝ) = ∑ i, v.conjugate i := by
  simp [Fin.sum_univ_four, Coordinates.conjugate]
  ring

private def loTerm (k u : ℤ) : ℤ := if 0 ≤ k then k*u else k*(u+1)
private def hiTerm (k u : ℤ) : ℤ := if 0 ≤ k then k*(u+1) else k*u

private def enclosure (v : Coordinates) (i : Fin 4) (term : ℤ → ℤ → ℤ) : ℚ :=
  let k₂ := if i=0 ∨ i=2 then v.b else -v.b
  let k₅ := if i=0 ∨ i=1 then v.c else -v.c
  let k₁₀ := if i=0 ∨ i=3 then v.e else -v.e
  ((10000*v.t+term k₂ 14142+term k₅ 22360+term k₁₀ 31622 : ℤ) : ℚ)/40000

private theorem term_bounds (k u : ℤ) (x : ℝ) (lo : (u:ℝ) ≤ x) (hi : x ≤ (u:ℝ)+1) :
    (loTerm k u : ℝ) ≤ k*x ∧ k*x ≤ (hiTerm k u : ℝ) := by
  by_cases pos : 0 ≤ k
  · have kpos : 0 ≤ (k:ℝ) := by exact_mod_cast pos
    simpa [loTerm,hiTerm,pos] using And.intro (mul_le_mul_of_nonneg_left lo kpos)
      (mul_le_mul_of_nonneg_left hi kpos)
  · have kneg : (k:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge pos)
    simpa [loTerm,hiTerm,pos] using And.intro (mul_le_mul_of_nonpos_left hi kneg)
      (mul_le_mul_of_nonpos_left lo kneg)

private theorem enclosures_correct (v : Coordinates) (i : Fin 4) :
    (enclosure v i loTerm : ℝ) ≤ v.conjugate i ∧ v.conjugate i ≤ (enclosure v i hiTerm : ℝ) := by
  let k₂ := if i=0 ∨ i=2 then v.b else -v.b
  let k₅ := if i=0 ∨ i=1 then v.c else -v.c
  let k₁₀ := if i=0 ∨ i=3 then v.e else -v.e
  have root (m l : ℕ) (low : l^2 ≤ m*10000^2) (high : m*10000^2 ≤ (l+1)^2) :
      (l:ℝ) ≤ Real.sqrt m*10000 ∧ Real.sqrt m*10000 ≤ l+1 := by
    have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
    have h1 : (l:ℝ)^2 ≤ m*10000^2 := by exact_mod_cast low
    have h2 : (m:ℝ)*10000^2 ≤ (l+1)^2 := by exact_mod_cast high
    constructor
    · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [h1,sq]
    · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [h2,sq]
  have bounds (k : ℤ) (m l : ℕ) (low : l^2 ≤ m*10000^2) (high : m*10000^2 ≤ (l+1)^2) :=
    term_bounds k l (Real.sqrt m*10000) (by simpa only [Int.cast_natCast] using (root m l low high).1)
      (by simpa only [Int.cast_natCast] using (root m l low high).2)
  have h₂ := bounds k₂ 2 14142 (by decide) (by decide)
  have h₅ := bounds k₅ 5 22360 (by decide) (by decide)
  have h₁₀ := bounds k₁₀ 10 31622 (by decide) (by decide)
  let L := 10000*v.t+loTerm k₂ 14142+loTerm k₅ 22360+loTerm k₁₀ 31622
  let H := 10000*v.t+hiTerm k₂ 14142+hiTerm k₅ 22360+hiTerm k₁₀ 31622
  let Z := (v.t+(k₂:ℝ)*Real.sqrt 2+(k₅:ℝ)*Real.sqrt 5+(k₁₀:ℝ)*Real.sqrt 10)/4
  change (((L:ℚ)/40000:ℚ):ℝ) ≤ Z ∧ Z ≤ (((H:ℚ)/40000:ℚ):ℝ)
  dsimp only [L,H,Z]
  push_cast
  norm_num only [Nat.cast_ofNat] at h₂ h₅ h₁₀
  constructor <;> linarith only [h₂.1,h₂.2,h₅.1,h₅.2,h₁₀.1,h₁₀.2]

private def meetsEstimate (v : Coordinates) : Bool :=
  let lo := fun i => enclosure v i loTerm
  let hi := fun i => enclosure v i hiTerm
  if v.t ≤ 16 ∧ v.polynomialData ∧ lo 0 ≤ 1 then
    decide ((∀ i, 0 < lo i) ∧
      (∑ j : Fin 3, (hi j.succ+3)^2/(5*(lo j.succ)^2+4)) < 41/10)
  else true

private def candidates : List Coordinates :=
  (List.range 17).flatMap fun (t : ℕ) => (List.range 23).flatMap fun (b : ℕ) =>
    (List.range 15).flatMap fun (c : ℕ) => (List.range 11).map fun (e : ℕ) =>
      ⟨t,(b:ℤ)-11,(c:ℤ)-7,(e:ℤ)-5⟩

private theorem mem_candidates (v : Coordinates) (h : v.t ≤ 16 ∧ v.polynomialData) : v ∈ candidates := by
  obtain ⟨t,b,c,e⟩ := v
  obtain ⟨tmax,tpos,bq,cq,eq,_⟩ := h
  simp only at tpos tmax bq cq eq
  have t2 : t^2 ≤ 256 := by nlinarith only [mul_nonneg (sub_nonneg.mpr tmax) (show 0 ≤ 16+t by omega)]
  have br : -11 ≤ b ∧ b ≤ 11 := by constructor <;> by_contra! H <;>
    first | nlinarith only [bq,t2,sq_nonneg (b-12),show 12 ≤ b by omega] | nlinarith only [bq,t2,sq_nonneg (b+12),show b ≤ -12 by omega]
  have cr : -7 ≤ c ∧ c ≤ 7 := by constructor <;> by_contra! H <;>
    first | nlinarith only [cq,t2,sq_nonneg (c-8),show 8 ≤ c by omega] | nlinarith only [cq,t2,sq_nonneg (c+8),show c ≤ -8 by omega]
  have er : -5 ≤ e ∧ e ≤ 5 := by constructor <;> by_contra! H <;>
    first | nlinarith only [eq,t2,sq_nonneg (e-6),show 6 ≤ e by omega] | nlinarith only [eq,t2,sq_nonneg (e+6),show e ≤ -6 by omega]
  unfold candidates
  refine List.mem_flatMap.mpr ⟨t.toNat,List.mem_range.mpr (show t.toNat < 17 by omega),List.mem_flatMap.mpr
    ⟨(b+11).toNat,List.mem_range.mpr (show (b+11).toNat < 23 by omega),List.mem_flatMap.mpr
    ⟨(c+7).toNat,List.mem_range.mpr (show (c+7).toNat < 15 by omega), List.mem_map.mpr
    ⟨(e+5).toNat,List.mem_range.mpr (show (e+5).toNat < 11 by omega),?_⟩⟩⟩⟩
  congr 1 <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem certificate : candidates.all meetsEstimate = true := by decide +kernel

/-- Exceptional field row of Lemma 9.4. Polynomial integrality and the d-number divisibilities
suffice when any conjugate at most one is deleted. -/
theorem correction_lt_of_polynomialData (v : Coordinates) (trace : v.t ≤ 16) (h : v.polynomialData)
    (small : v.conjugate 0 ≤ 1) :
    (∑ j : Fin 3, (v.conjugate j.succ+3)^2/(5*(v.conjugate j.succ)^2+4)) < 41/10 := by
  have z0 : enclosure v 0 loTerm ≤ 1 := by exact_mod_cast ((enclosures_correct v 0).1.trans small)
  have checked := List.all_eq_true.mp certificate v (mem_candidates v ⟨trace,h⟩)
  have guard : v.t ≤ 16 ∧ v.polynomialData ∧ enclosure v 0 loTerm ≤ 1 := ⟨trace,h,z0⟩
  unfold meetsEstimate at checked
  rw [ite_eq_left guard] at checked
  obtain ⟨pos,total⟩ := of_decide_eq_true checked
  have realTotal : (∑ j : Fin 3, ((enclosure v j.succ hiTerm : ℝ)+3)^2/
      (5*(enclosure v j.succ loTerm : ℝ)^2+4)) < 41/10 := by
    have cast := (Rat.cast_lt (K := ℝ)).mpr total
    simp only [Fin.sum_univ_three] at cast ⊢
    push_cast at cast
    exact cast
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) realTotal
  obtain ⟨lo,hi⟩ := enclosures_correct v i.succ
  have lp : 0 < (enclosure v i.succ loTerm : ℝ) := by exact_mod_cast pos i.succ
  have square := (sq_le_sq₀ lp.le (lp.le.trans lo)).mpr lo
  calc
    _ ≤ ((enclosure v i.succ hiTerm : ℝ)+3)^2/(5*(v.conjugate i.succ)^2+4) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (sq_le_sq₀ (by linarith only [lp,lo]) (by linarith only [lp,lo,hi])).mpr
      linarith only [hi]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [square])

/-- The integral-basis version, in the notation of the paper. -/
theorem correction_lt (v : Coordinates) (h : v.admissible) (_least : ∀ i, v.conjugate 0 ≤ v.conjugate i)
    (small : v.conjugate 0 ≤ 1) :
    (∑ j : Fin 3, (v.conjugate j.succ+3)^2/(5*(v.conjugate j.succ)^2+4)) < 41/10 :=
  correction_lt_of_polynomialData v h.1 h.2.2.2.2.2.2 small

end CatLib.RankFour.QuarticBounds.Biquadratic
