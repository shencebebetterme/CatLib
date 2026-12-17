/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:54:53 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.ChamberOrbit
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Closed chambers and reflection in a common wall -/

@[expose] public section
namespace CatLib.LieTheory
open RootPairing Set
variable {ι M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)

/-- The closure of a chamber is the intersection of its weak root half-spaces.
Every boundary point is approximated from inside along the ray towards the chamber's signs. -/
theorem closure_weylChamberAt {s : M} (hs : ∀ i, P.coroot' i s ≠ 0) :
    closure (weylChamberAt P s) = {z | ∀ i, 0 ≤ P.coroot' i s * P.coroot' i z} := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rw [weylChamberAt_eq_signRegion P hs]
      exact fun _ hx i => (hx i).le
    · rw [show {z | ∀ i, 0 ≤ P.coroot' i s * P.coroot' i z} =
          ⋂ i, {z | 0 ≤ P.coroot' i s * P.coroot' i z} from Set.ext fun _ => by simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const
        (continuous_const.mul (P.coroot' i).continuous_of_finiteDimensional)
  · intro z hz
    let f (r : ℝ) := z + r • s
    have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have lim := mem_closure_image cont.continuousAt (show (0 : ℝ) ∈ closure (Ioi 0) by simp)
    have img : f '' Ioi 0 ⊆ weylChamberAt P s := by
      rintro _ ⟨r, hr, rfl⟩
      rw [weylChamberAt_eq_signRegion P hs]
      intro i
      simp only [f, map_add, map_smul, smul_eq_mul, mul_add]
      have := mul_pos hr (mul_self_pos.mpr (hs i))
      nlinarith [hz i]
    simpa [f] using closure_mono img lim

/-- A point of a closed chamber lies on its boundary exactly when a coroot vanishes. -/
theorem mem_frontier_weylChamberAt [Finite ι] {s z : M} (hs : ∀ i, P.coroot' i s ≠ 0) :
    z ∈ frontier (weylChamberAt P s) ↔ z ∈ closure (weylChamberAt P s) ∧ ∃ i, P.coroot' i z = 0 := by
  have ho : IsOpen (weylChamberAt P s) := by
    rw [weylChamberAt_eq_signRegion P hs, show {v | ∀ i, 0 < P.coroot' i s * P.coroot' i v} =
      ⋂ i, {v | 0 < P.coroot' i s * P.coroot' i v} from Set.ext fun _ => by simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (continuous_const.mul (P.coroot' i).continuous_of_finiteDimensional)
  rw [frontier, ho.interior_eq, Set.mem_sdiff]
  refine and_congr_right fun hz => ?_
  rw [closure_weylChamberAt P hs] at hz
  rw [weylChamberAt_eq_signRegion P hs]
  change (¬ ∀ i, 0 < P.coroot' i s * P.coroot' i z) ↔ _
  push Not
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (mul_eq_zero.mp (le_antisymm hi (hz i))).resolve_left (hs i)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi]⟩

/-- Every nonzero regular point belongs to a chamber with points of arbitrarily large norm. -/
theorem weylChamberAt_unbounded {s : M} (hs : ∀ i, P.coroot' i s ≠ 0) (hs0 : s ≠ 0) :
    ¬ Bornology.IsBounded (weylChamberAt P s) := by
  intro h
  obtain ⟨C,hC⟩ := h.exists_norm_le
  let r := (|C| + 1) / ‖s‖
  have hn := norm_pos_iff.mpr hs0
  have hr : 0 < r := div_pos (by positivity) hn
  have hm : r • s ∈ weylChamberAt P s := by
    rw [weylChamberAt_eq_signRegion P hs]
    intro i
    simp only [map_smul, smul_eq_mul]
    nlinarith [mul_pos hr (mul_self_pos.mpr (hs i))]
  have hb := hC _ hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, show r * ‖s‖ = |C| + 1 from div_mul_cancel₀ _ hn.ne'] at hb
  linarith [le_abs_self C]

private lemma sign_agree (a s t : ℝ) (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (has : 0 ≤ a * s) (hat : 0 ≤ a * t) : 0 < s * t := by
  rcases ha.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg ((nonpos_of_mul_nonneg_right has h).lt_of_ne hs)
      ((nonpos_of_mul_nonneg_right hat h).lt_of_ne ht)
  · exact mul_pos ((nonneg_of_mul_nonneg_right has h).lt_of_ne hs.symm)
      ((nonneg_of_mul_nonneg_right hat h).lt_of_ne ht.symm)

/-- Reflection across a wall exchanges the two adjacent chambers. The common wall
point `z` is in its relative interior: every vanishing coroot there defines the
same hyperplane as `i`. The two chamber points lie on opposite sides of that wall. -/
theorem reflection_commonWall {s t z : M} (hs : ∀ k, P.coroot' k s ≠ 0)
    (ht : ∀ k, P.coroot' k t ≠ 0) (i : ι) (hiz : P.coroot' i z = 0)
    (wall : ∀ k, P.coroot' k z = 0 → ∃ a : ℝ, a ≠ 0 ∧ P.coroot' k = a • P.coroot' i)
    (hzs : z ∈ closure (weylChamberAt P s)) (hzt : z ∈ closure (weylChamberAt P t))
    (opp : P.coroot' i s * P.coroot' i t < 0) :
    (P.reflection i) '' weylChamberAt P s = weylChamberAt P t := by
  let w := weylGroup.ofIdx P i
  have hw : ∀ k, P.coroot' k (w • s) ≠ 0 := weylGroup_regular P hs w
  change (fun x : M => w • x) '' _ = _
  rw [weylGroup_chamber_image P hs w]
  apply (connectedComponentIn_eq (x := t) (y := w • s) ?_).symm
  change w • s ∈ weylChamberAt P t
  rw [weylChamberAt_eq_signRegion P ht]
  rw [closure_weylChamberAt P hs] at hzs
  rw [closure_weylChamberAt P ht] at hzt
  intro k
  by_cases hk : P.coroot' k z = 0
  · obtain ⟨a, ha, hak⟩ := wall k hk
    change 0 < P.coroot' k t * P.coroot' k (P.reflection i s)
    rw [hak]
    simp only [LinearMap.smul_apply, smul_eq_mul, P.reflection_apply, map_sub, map_smul,
      P.root_coroot'_eq_pairing, P.pairing_same]
    nlinarith [mul_pos (mul_self_pos.mpr ha) (neg_pos.mpr opp)]
  · have fixz : P.reflection i z = z := by simp [P.reflection_apply, hiz]
    have hz' := hzs (P.reflectionPerm i k)
    rw [← P.coroot'_reflection, ← P.coroot'_reflection, fixz] at hz'
    exact sign_agree _ _ _ hk (ht k) (hw k) (by simpa [mul_comm] using hzt k)
      (by change 0 ≤ P.coroot' k z * P.coroot' k (P.reflection i s); rwa [mul_comm])

end CatLib.LieTheory
