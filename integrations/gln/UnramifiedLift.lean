/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:26:32 +08:00
-/
import integrations.gln.SeparatingFunctions

/-! # Uniqueness of lifts at an unramified point

Semilinear automorphisms fixing the coordinate and agreeing on constants
are determined by the place they carry an unramified point to.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
variable [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]
variable {p n : ℕ} {B : Type} {b : B → K}
variable {φ : K →+* K} {s t : ConstantPreservingAut₃ K E} {a : K} {w : HPlace K E}

structure Lift (s : ConstantPreservingAut₃ K E) (φ : K →+* K) : Prop where
  constant : ∀ c, s.σ (algebraMap K E c) = algebraMap K E (φ c)
  fix : s.σ (coord K E) = coord K E

omit [IsAlgClosed K] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
  [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E] in
theorem push_zero (s : ConstantPreservingAut₃ K E) (w : HPlace K E) (z : E) :
    (w.push s.inv).val.valuation z < 1 ↔ w.val.valuation (s.σ z) < 1 := by
  have e := HPlace.push_lt_iff s.inv w z 1
  rw [map_one,map_one,map_one] at e
  exact e

theorem Lift.infinity (m : Lift s φ) (w : HPlace K E) :
    loc (w.push s) ≠ none ↔ loc w ≠ none := by
  rw [coord_regular,coord_regular]
  change s.σ.symm (coord K E) ∈ w.val ↔ _
  rw [s.σ.symm_apply_eq.mpr m.fix.symm]

theorem Lift.push_mark (m : Lift s φ) (c : K) (l : loc w = some c) :
    loc (w.push s) = some (φ c) := by
  rw [has_value]
  have e : s.σ.symm (shift (coord K E) (φ c)) = shift (coord K E) c :=
    s.σ.symm_apply_eq.mpr (by rw [shift,shift,map_sub,m.fix,m.constant])
  simpa only [map_one,e] using
    (HPlace.push_lt_iff s w (shift (coord K E) (φ c)) 1).mpr
      (by rw [map_one,e]; exact (has_value _ _).mp l)

theorem Lift.marked (m : Lift s φ) (fixed : ∀ i, φ (b i) = b i)
    (h : tag b w ≠ none) : tag b (w.push s) ≠ none := by
  obtain ⟨i,e⟩ := Option.ne_none_iff_exists'.mp h
  have z := tagged w e
  intro k
  apply (no_tag _).mp k i
  cases i with
  | none => exact not_ne_iff.mp (fun y => (m.infinity w).mp y z)
  | some i =>
    have l := m.push_mark _ z
    rw [fixed i] at l
    exact l

theorem Lift.stable (m : Lift s φ) (H : Bounds K E p n b) (fixed : ∀ i, φ (b i) = b i)
    (h : ℕ) (z : E) (hz : z ∈ H.marks.level h) : s.σ z ∈ H.marks.level h := by
  by_cases nz : z = 0
  · subst z
    rw [map_zero]
    exact (H.marks.level h).zero_mem
  apply H.marks.mem_level.mpr
  intro v
  obtain ⟨u,rfl⟩ : ∃ u, HPlace.push s u = v := ⟨_,HPlace.push_inv s v⟩
  have bd := (H.marks.mem_level.mp hz u).resolve_left nz
  right
  change -H.marks.budgetAt h (u.push s) ≤ (order (u.push s)).v (s.σ z)
  rw [order,order_push _ s u nz]
  refine le_trans ?_ bd
  apply neg_le_neg
  change (if tag b u = none then 0 else (h : ℤ)) ≤ if tag b (u.push s) = none then 0 else (h : ℤ)
  by_cases e : tag b u = none
  · rw [ite_eq_left e]; split <;> omega
  rw [ite_eq_right e,ite_eq_right (m.marked fixed e)]

theorem Lift.fixes_point (m : Lift s φ) (H : Bounds K E p n b)
    (good : tag b w = none)
    (ev : ∀ h, ∀ z ∈ H.marks.level h, value (curve K E) w (s.σ z) = φ (value (curve K E) w z))
    (fixed : ∀ i, φ (b i) = b i) :
    ∀ z, z ∈ w.val → s.σ z ∈ w.val := by
  have v : loc (w.push s.inv) ≠ none := (m.infinity _).mp
    (by rw [HPlace.push_inv]; exact at_ordinary good)
  have eq : w = w.push s.inv := by
    apply H.point_injective (at_ordinary good) v
    intro h z hz l
    rw [push_zero]
    have x := (value_iff (curve K E) w (H.regular_at good hz) 0).mpr (by simpa using l)
    have y := ev h z hz
    rw [x,map_zero] at y
    simpa using (value_iff (curve K E) w (H.regular_at good (m.stable H fixed h z hz)) 0).mp y
  intro z h
  change z ∈ (w.push s.inv).val
  rwa [← eq]

theorem digits (l : loc w = some a) (unr : ramIndex w = 1) (z : E) (m : z ∈ w.val) :
    ∃ (c : K) (y : E), y ∈ w.val ∧ z = algebraMap K E c + shift (coord K E) a * y := by
  let c := value (curve K E) w z
  let u := shift (coord K E) a
  let d := z - algebraMap K E c
  have lt : w.val.valuation d < 1 := (value_iff (curve K E) w m c).mp rfl
  have nz : u ≠ 0 := shift_ne_zero a
  refine ⟨c,d / u,?_,by rw [mul_div_cancel₀ _ nz]; exact (add_sub_cancel _ _).symm⟩
  by_cases t : d = 0
  · rw [t,zero_div]; exact w.val.zero_mem
  rw [← regular (curve K E)]
  right
  have pos : 0 < (order w).v d := (positive (curve K E) w t).mpr lt
  have eq := (order w).mul u (d/u) nz (div_ne_zero t nz)
  have e : (order w).v u = 1 := (order_finite w l).trans (by rw [unr,Nat.cast_one])
  rw [mul_div_cancel₀ _ nz,e] at eq
  change 0 ≤ (order w).v (d / u)
  omega

theorem Lift.unique (ms : Lift s φ) (mt : Lift t φ)
    (l : loc w = some a) (unr : ramIndex w = 1) (fixed : φ a = a)
    (ps : ∀ z ∈ w.val, s.σ z ∈ w.val) (pt : ∀ z ∈ w.val, t.σ z ∈ w.val) :
    ∀ z : E, s.σ z = t.σ z := by
  let u := shift (coord K E) a
  have vu : (order w).AtLeast 1 u :=
    .inr (le_of_eq ((order_finite w l).trans (by rw [unr,Nat.cast_one])).symm)
  have agree (n : ℕ) : ∀ z ∈ w.val, (order w).AtLeast n (s.σ z - t.σ z) := by
    induction n with
    | zero =>
      intro z m
      rw [Nat.cast_zero,order,regular]
      exact w.val.sub_mem (ps _ m) (pt _ m)
    | succ n ih =>
      intro z m
      obtain ⟨c,y,my,rfl⟩ := digits l unr _ m
      rw [shift,map_add,map_add,map_mul,map_mul,map_sub,map_sub,ms.constant,mt.constant,
        ms.constant,mt.constant,ms.fix,mt.fix,fixed,add_sub_add_left_eq_sub,← mul_sub]
      rw [Nat.cast_succ,add_comm]
      exact vu.mul (ih y my)
  have same (z) (m : z ∈ w.val) : s.σ z = t.σ z := by
    by_contra ne
    have c := fun n => (agree n z m).resolve_left (sub_ne_zero.mpr ne)
    have h := c (((order w).v (s.σ z - t.σ z)).natAbs + 1)
    omega
  intro z
  rcases w.val.mem_or_inv_mem z with m|m
  · exact same _ m
  simpa using same _ m

end CatLib.Frobenius.Gln.TameLine
