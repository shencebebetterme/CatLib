/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:19:12 +08:00
-/
import CatLib.FusionCategory.Frobenius.SimultaneousResidues
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.Main
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

/-! # Normalized orders and the zero count on a curve over a closed field -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
variable (H : IsFunField K E)

def divisor (z : E) : HDiv K E :=
  if h : z = 0 then 0 else ((CBaseT_base K E H).2.2.1 z h).choose

theorem principal {z : E} (nz : z ≠ 0) : IsDivOf K E z (divisor H z) := by
  rw [divisor, dite_eq_right nz]
  exact ((CBaseT_base K E H).2.2.1 z nz).choose_spec

include H in
theorem unif (w : HPlace K E) : ∃ t, IsUnif w t := (CBaseT_base K E H).2.1 w

theorem ord_eq {w : HPlace K E} {t z : E} (ht : IsUnif w t) (nz : z ≠ 0) (d : ℤ) :
    divisor H z w = d ↔ w.1.valuation z = w.1.valuation t ^ d := by
  rw [principal H nz w t ht]
  exact (zpow_right_strictAnti₀ (lt_of_le_of_ne zero_le (Voc_unif_ne_zero w ht).symm)
    ht.1).injective.eq_iff.symm

theorem ord_le {w : HPlace K E} {y z : E} (ny : y ≠ 0) (nz : z ≠ 0) :
    divisor H y w ≤ divisor H z w ↔ w.1.valuation z ≤ w.1.valuation y := by
  obtain ⟨t,ht⟩ := unif H w
  rw [principal H ny w t ht, principal H nz w t ht]
  exact (zpow_le_zpow_iff_right_of_lt_one₀
    (lt_of_le_of_ne zero_le (Voc_unif_ne_zero w ht).symm) ht.1).symm

def atPlace (w : HPlace K E) : OrderAt E where
  v z := divisor H z w
  mul y z ny nz := by
    obtain ⟨t,ht⟩ := unif H w
    rw [ord_eq H ht (mul_ne_zero ny nz),map_mul,principal H ny w t ht,principal H nz w t ht,
      zpow_add₀ (Voc_unif_ne_zero w ht)]
  add y z ny nz na := by
    rw [min_le_iff,ord_le H ny na,ord_le H nz na,← le_max_iff]
    exact w.1.valuation.map_add _ _

theorem regular (w : HPlace K E) (z : E) :
    (atPlace H w).AtLeast 0 z ↔ z ∈ w.val := by
  by_cases nz : z = 0
  · subst z
    exact iff_of_true ((atPlace H w).zero _) w.val.zero_mem
  rw [OrderAt.AtLeast,or_iff_right nz,← (atPlace H w).one]
  exact (ord_le H one_ne_zero nz).trans (by rw [map_one,w.1.valuation_le_one_iff])

theorem positive (w : HPlace K E) {z : E} (nz : z ≠ 0) :
    0 < (atPlace H w).v z ↔ w.1.valuation z < 1 := by
  rw [← (atPlace H w).one,← not_le,← not_le (b := w.1.valuation z)]
  exact not_congr ((ord_le H nz one_ne_zero).trans (by rw [map_one]))

theorem order_push (s : ConstantPreservingAut₃ K E) (w : HPlace K E) {z : E} (nz : z ≠ 0) :
    (atPlace H (w.push s)).v (s.σ z) = (atPlace H w).v z := by
  obtain ⟨t,ht⟩ := unif H (w.push s)
  apply (ord_eq H ht (show s.σ z ≠ 0 by simpa using nz) _).mpr
  rw [← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,RingEquiv.symm_apply_apply]
  exact principal H nz w _ (IsUnif.of_push s w ht)

theorem sum_indicator {α : Type} {s u : Finset α} (sub : s ⊆ u) (d : ℤ) :
    ∑ w ∈ u, (if w ∈ s then d else 0) = s.card * d := by
  rw [← Finset.sum_filter,show u.filter (· ∈ s) = s from Finset.filter_mem_eq_inter |>.trans
    (Finset.inter_eq_right.mpr sub),Finset.sum_const,nsmul_eq_mul]

/-- A principal divisor has degree zero, and every geometric point has
degree one. Thus a coarse pole constraint suffices for injectivity. -/
theorem count {s P : Finset (HPlace K E)} {d : ℕ} {z : E} (nz : z ≠ 0)
    (zeros : ∀ w ∈ s, w.1.valuation z < 1)
    (poles : ∀ w, (atPlace H w).AtLeast (if w ∈ P then -(d : ℤ) else 0) z) :
    s.card ≤ P.card * d := by
  let D := divisor H z
  let u := D.support ∪ (s ∪ P)
  have su : s ⊆ u := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have pu : P ⊆ u := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  have du : D.support ⊆ u := Finset.subset_union_left
  have deg : ∑ w ∈ u, D w = 0 := by
    have y := PadicSections.K.deg_principal_eq_zero K E H D ⟨z,nz,principal H nz⟩
    rw [HDiv.deg,Finsupp.sum_of_support_subset D du _ (by simp)] at y
    simpa only [(CBaseT_base K E H).2.2.2.2.2.1,Nat.cast_one,mul_one] using y
  have le : ∑ w ∈ u, (if w ∈ s then (1 : ℤ) else 0) ≤
      ∑ w ∈ u, (D w + if w ∈ P then (d : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro w _
    have m : (if w ∈ P then -(d : ℤ) else 0) ≤ D w := (poles w).resolve_left nz
    split
    · rename_i h
      have l : 0 < D w := (positive H w nz).mpr (zeros w h)
      split <;> omega
    by_cases h : w ∈ P <;> simp only [h,↓reduceIte] at * <;> omega
  rw [Finset.sum_add_distrib,deg,zero_add,sum_indicator su,sum_indicator pu,mul_one] at le
  exact_mod_cast le

end CatLib.Frobenius.Gln.TameLine
