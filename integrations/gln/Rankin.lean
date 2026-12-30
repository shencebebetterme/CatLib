/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:37:41 +08:00
-/
import AnabelianGeometry.Foundations.Statements.CuspFormsGLn.RankinSelberg
import CatLib.FusionCategory.Frobenius.RankinMoments

/-! # Detecting a constant twist by the poles of a partial L-function

The first input is gln's Rankin–Selberg pole classification at all
places outside a finite set. The estimates on the zeros enter separately.
At a point of large degree the two traces are allowed to differ.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Rankin
open CatLib.Frobenius.External.Companion
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open HE HR B2 Classical
variable {ka K E : Type} [Field ka] [Field K] [Algebra ka K] [Field E]

variable {S : ValuationSubringSet K} {A T : Sat ka K E} {sq : E}
  {m b C : ℕ} {q : ℝ} {io : E →+* ℂ}

/-- A place together with a positive power of its Frobenius, specified
by the degree of the resulting rational point. -/
structure Point (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (S : ValuationSubringSet K) (n : ℕ) where
  v : P ka K
  mem : v.1 ∉ S
  dvd : v.deg ∣ n

def value (io : E →+* ℂ) (A : Sat ka K E) (x : Point ka K S m) :=
  io (psm (A x.v) (m / x.v.deg))

private theorem power_prod (A T : Sat ka K E) (v : P ka K) (n : ℕ) :
    psm (A.mul T v) n = psm (A v) n * psm (T v) n := by
  simp only [Sat.mul,psm,Multiset.map_bind,Multiset.sum_bind,Multiset.map_map,
    Function.comp_def,mul_pow,Multiset.sum_map_mul_left,Multiset.sum_map_mul_right]

theorem sum_eq (D : Sat ka K E)
    (e : ∀ x : Point ka K S m, value io T x = value io A x) :
    (T.mul D).sn S m = (A.mul D).sn S m := by
  apply finsum_congr
  intro v
  apply finsum_congr
  intro hv
  simp only [power_prod,io.injective (e ⟨v,hv.1,hv.2⟩)]

theorem witness (D : Sat ka K E) (nz : io ((A.mul D).sn S m) ≠ 0) :
    ∃ x : Point ka K S m, value io A x ≠ 0 := by
  by_contra! h
  apply nz
  rw [← map_zero io]
  apply congrArg io
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  by_cases hv : v.1 ∉ S ∧ v.deg ∣ m
  swap
  · simp [hv]
  have e := h ⟨v,hv.1,hv.2⟩
  unfold value at e
  rw [map_eq_zero_iff io io.injective] at e
  simp [power_prod,e,hv]

theorem value_twist {c : E} (tw : ∀ v : P ka K, v.1 ∉ S → T v = A.tw c v)
    (x : Point ka K S m) :
    value io T x = io c ^ m * value io A x := by
  unfold value
  rw [tw x.v x.mem,Sat.tw,psm,Multiset.map_map]
  simp only [Function.comp_def,mul_pow,Multiset.sum_map_mul_left,← pow_mul,
    Nat.mul_div_cancel' x.dvd,map_mul,map_pow,psm]

theorem map_power (io : E →+* ℂ) (s : Multiset E) (m : ℕ) :
    io (psm s m) = powerSum (s.map io) m := by
  simp [psm,powerSum,map_multiset_sum]

structure Estimate (io : E →+* ℂ) (S : ValuationSubringSet K) (sq : E)
    (A T : Sat ka K E) (q : ℝ) (C m : ℕ) where
  zeros : Multiset E
  poles : Multiset E
  pair : IsRankinSelbergRootsPoles sq S T A zeros poles
  norm : ∀ a ∈ zeros, ‖io a‖ ≤ √q
  size : zeros.card ≤ C * m

def Estimate.sum (h : Estimate io S sq A T q C m) (hm : 0 < m) {z : ℂ}
    (eq : io ((T.mul A.inv).sn S m) = z) : PolarSum q C m z where
  zeros := h.zeros.map io
  poles := h.poles.map io
  formula := by rw [← eq,h.pair.1.2 m hm,map_sub,map_power,map_power]
  bound := Multiset.forall_mem_map_iff.mpr h.norm
  size := by rw [Multiset.card_map]; exact h.size

theorem Estimate.twist (h : Estimate io S sq A T q C m) (hq : io (sq^2) = (q : ℂ))
    (nz : sq ^ 2 ≠ 0) {a : ℂ} (ha : a ∈ h.poles.map io) :
    ∃ c : ℂ, a = (q : ℂ) * c ∧ ∀ {n : ℕ} (x : Point ka K S n),
      value io T x = c ^ n * value io A x := by
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
  let d := y / sq^2
  have e : sq^2 * d = y := mul_div_cancel₀ _ nz
  have tw := (h.pair.2.2.2 d).mp (e.symm ▸ hy)
  exact ⟨io d, by rw [← hq,← map_mul,e],fun x => value_twist tw x⟩

private theorem cancel (a u : ℂ) (nz : u ≠ 0) (e : u = a * u) : a = 1 :=
  mul_right_cancel₀ nz (e.symm.trans (one_mul u).symm)

/-- The auxiliary point w and the point x under investigation both
have nonzero trace. Agreement is known at w and in degree m. -/
theorem comparison (diag : Estimate io S sq A A q C m)
    (mixed : Estimate io S sq A T q C m) (hm : 0 < m) (hq : io (sq^2) = (q : ℂ))
    (nz : sq ^ 2 ≠ 0)
    (w : Point ka K S b) (hw : value io A w ≠ 0) (eqw : value io T w = value io A w)
    (x : Point ka K S (m+b)) (hx : value io A x ≠ 0)
    (eq : ∀ y : Point ka K S m, value io T y = value io A y) :
    Nonempty (RankinComparison q C b m (value io A x) (value io T x)) := by
  let z := io ((A.mul A.inv).sn S m)
  have ez : io ((T.mul A.inv).sn S m) = z := congrArg io (sum_eq _ eq)
  refine ⟨⟨z,diag.sum hm rfl,mixed.sum hm ez,?_,?_,?_⟩⟩
  · refine Multiset.mem_map.mpr ⟨sq^2,?_,hq⟩
    rw [← mul_one (sq ^ 2),diag.pair.2.2.2]
    intro v _
    simp [Sat.tw]
  · intro a ha
    obtain ⟨c,ec,hc⟩ := diag.twist hq nz ha
    have eb := cancel _ _ hw (hc w)
    have en := cancel _ _ hx (hc x)
    rw [pow_add,eb,mul_one] at en
    rw [ec,mul_pow,en,mul_one]
  intro a ha
  obtain ⟨c,_,hc⟩ := mixed.twist hq nz ha
  refine ⟨c,cancel _ _ hw (eqw.symm.trans (hc w)),?_,hc x⟩
  by_cases zero : z = 0
  · rw [zero,mul_zero]
  obtain ⟨y,hy⟩ := witness (A := A) A.inv zero
  rw [cancel _ _ hy ((eq y).symm.trans (hc y)),one_mul]

/-- A nonzero common trace in degree b bounds the number of poles.
The pole parameters form a subset of the b-th roots of unity. -/
theorem poles_le {B B' : Multiset E}
    (pair : IsRankinSelbergRootsPoles sq S T A B B') (nz : sq ^ 2 ≠ 0)
    (hb : 0 < b) (w : Point ka K S b) (hw : value io A w ≠ 0)
    (eqw : value io T w = value io A w) : B'.card ≤ b := by
  let L := (Polynomial.nthRoots b (1 : E)).map (sq^2 * ·)
  have inc : B' ≤ L := by
    apply (Multiset.le_iff_subset pair.2.1).mpr
    intro a ha
    let c := a / sq^2
    have e : sq^2 * c = a := mul_div_cancel₀ _ nz
    have tw := (pair.2.2.2 c).mp (e.symm ▸ ha)
    have h : io c ^ b = 1 := cancel _ _ hw (eqw.symm.trans (value_twist tw w))
    refine Multiset.mem_map.mpr ⟨c,(Polynomial.mem_nthRoots hb).mpr ?_,e⟩
    exact io.injective (by rw [map_pow,map_one,h])
  exact (Multiset.card_le_card inc).trans
    (by unfold L; rw [Multiset.card_map]; exact Polynomial.card_nthRoots _ _)

end CatLib.Frobenius.Gln.Rankin
