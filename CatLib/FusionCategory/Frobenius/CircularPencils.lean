/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:48:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PivotPencils

/-! # Shrinking loops about a coordinate hyperplane -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open scoped unitInterval
variable {X Q : Type} [TopologicalSpace X] [Group Q]

variable {a : Ordered n} {c : Fin n → ℂ} {m : ℕ} {T : Reading (Ordered n) Q}

open Filter Shrinking
variable {b : Fin (n+1) → Form n} {i : Fin n} {d : Space n}

namespace Pencil
variable (P : Pencil b i d) {r : ℂ}

def u (j : Fin n) := P.center (some j)
def v (j : Fin n) := P.offset (some j)

theorem original (j) : P.u j + P.v j = d.val j := congrFun P.sum (some j)

def Tiny (r : ℂ) : Prop := r ≠ 0 ∧ ∀ j k, P.u j ≠ P.u k →
  ‖r * P.v j‖ + ‖r * P.v k‖ < ‖P.u j - P.u k‖

theorem small : ∀ᶠ l in (towards : Filter ℕ), P.Tiny (radius l).val := by
  have zero : Tendsto (fun l => ((radius l).val : ℂ)) (towards : Filter ℕ) (𝓝 0) := by
    simpa using! (Complex.continuous_ofReal.tendsto 0).comp radius_limit
  apply Eventually.and (Eventually.of_forall fun l => Complex.ofReal_ne_zero.mpr (radius l).2.1.ne')
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  by_cases e : P.u j = P.u k
  · exact Eventually.of_forall fun _ m => (m e).elim
  have t := (zero.mul_const (P.v j)).norm.add (zero.mul_const (P.v k)).norm
  simp only [zero_mul,norm_zero,zero_add] at t
  exact (t.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr e)))).mono fun _ h _ => h

variable {P}

theorem Tiny.mul (h : P.Tiny r) (t : Circle) : P.Tiny (r * t.val) := by
  refine ⟨mul_ne_zero h.1 t.coe_ne_zero,fun j k e => ?_⟩
  simpa only [norm_mul,Circle.norm_coe,mul_one] using h.2 j k e

theorem Tiny.injective (h : P.Tiny r) : Injective (normalized (P.atScale r)) := by
  intro j k eq
  have e : P.u j + r * P.v j = P.u k + r * P.v k :=
    (div_left_inj' (P.denominator r h.1)).mp eq
  by_cases t : P.u j = P.u k
  · rw [t] at e
    have l := mul_left_cancel₀ h.1 (add_left_cancel e)
    exact d.2.1 (by rw [← P.original,← P.original,t,l])
  have l : P.u j - P.u k = r * P.v k - r * P.v j := by linear_combination e
  exact ((h.2 j k t).not_ge (by rw [l,add_comm]; exact norm_sub_le _ _)).elim

def point (h : P.Tiny r) : Space n := by
  refine ⟨_,h.injective,?_⟩
  change form (normalized (P.atScale r)) (some none) ≠ 0
  rw [normalized_form _ (P.denominator _ h.1)]
  exact div_ne_zero (P.special _ h.1 P.basis.mass) (P.denominator _ h.1)

def path (h : P.Tiny r) : C(Circle,Space n) where
  toFun t := point (h.mul t)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact Continuous.div
      (f := fun t : Circle => P.u j + r*t.val * P.v j) (g := fun t =>
        P.center none + r*t.val * P.offset none) (by fun_prop) (by fun_prop)
      (fun t => P.denominator _ (h.mul t).1)

def orderedPath (h : P.Tiny r) : C(Circle,Ordered n) where
  toFun t := ⟨(path h t).val,(path h t).2.1⟩
  continuous_toFun := (path h).continuous.subtype_val.subtype_mk _

theorem point_val (h : P.Tiny r) (t : Circle) (j) :
    (orderedPath h t).val j = (P.u j + r*t.val*P.v j) / P.atScale (r*t.val) none := rfl

theorem gap (h : P.Tiny r) :
    Apart (orderedPath h 1) (fun j => P.u j / P.atScale r none) := by
  intro j k e
  have q := P.denominator _ h.1
  have t := h.2 j k (fun w => e (congrArg (· / _) w))
  simp only [point_val,Circle.coe_one,mul_one,← sub_div,add_sub_cancel_left,norm_div,← add_div]
  exact div_lt_div_of_pos_right t (norm_pos_iff.mpr q)

theorem horizontal (disk : DiskOrders T m) (h : P.Tiny r) : around T (orderedPath h) ^ m = 1 := by
  rcases P.kind with e|e
  · apply counter_order disk (gap h)
    intro t j
    simp only [point_val,e,Circle.coe_one,mul_one]
    field_simp [t.coe_ne_zero,h.1]
    ring
  have a : orderedPath h = (gap h).all := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    funext j
    change _ = Apart.move (orderedPath h 1) (fun j => P.u j / P.atScale r none) (fun _ => t) j
    simp only [Apart.move,point_val,e,Circle.coe_one,mul_one,div_one]
    ring
  rw [a]
  exact (gap h).all_order disk

end Pencil

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
