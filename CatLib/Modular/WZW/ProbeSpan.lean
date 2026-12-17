/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:56:30 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeTop
public import CatLib.Modular.WZW.ProbeValue
public import CatLib.Modular.WZW.CharacterWeights

/-! # Orbit sums detected by finite-dimensional type-one probes

The tensor probes are triangular in dominant integral height. Consequently,
an invariant function whose weight sums vanish on all probes is zero.
Applying this to a Weyl average detects orbit sums at arbitrary labels,
including singular ones, without requiring a character formula for simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (t : DynkinType) (k : ℕ)
local notation "L" => t.levelForm.lattice

theorem height_nonneg (a : Fin t.rank → ℤ) (ha : ∀ i, 0 ≤ a i) : 0 ≤ t.height a := by
  suffices ∀ l, 0 ≤ t.wordExponent l a from this t.pivotWord
  intro l
  induction l with
  | nil => simp [wordExponent]
  | cons i l ih =>
    change 0 ≤ (t.d i : ℤ) * a i + t.wordExponent l a
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (ha i)) ih

theorem zero_of_probe_sums (hk : 1 ≤ k) (f : L → ℂ)
    (hinv : ∀ w x, f (t.onLattice w x) = f x)
    (hprobe : ∀ (Y : t.TypeOneModules k) [Fintype Y.obj.Index],
      ∑ i, f (t.dynkinCoordinates.symm (Y.obj.p.degree i)) = 0)
    (x : L) : f x = 0 := by
  obtain ⟨w,hd,-⟩ := t.dominant_representative x
  rw [← hinv w x]
  suffices ∀ n : ℕ, ∀ z : L, (∀ i, 0 ≤ t.dynkinCoordinates z i) →
      t.height (t.dynkinCoordinates z) ≤ n → f z = 0 from
    this (t.height (t.dynkinCoordinates (t.onLattice w x))).toNat _ hd (by omega)
  clear hd w x
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hd hx
    obtain ⟨Y,hY⟩ := t.exists_probe k hk _ hd
    let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
    let μ := fun i => t.dynkinCoordinates.symm (Y.obj.p.degree i)
    have top (i : Y.obj.Index) (hi : f (μ i) ≠ 0) : f (μ i) = f x := by
      obtain ⟨w,hd',-⟩ := t.dominant_representative (μ i)
      let z := t.onLattice w (μ i)
      rw [← hinv w (μ i)] at hi ⊢
      have he : t.height (t.dynkinCoordinates x) ≤ t.height (t.dynkinCoordinates z) := by
        by_contra! hlt
        have nn : 0 ≤ t.height (t.dynkinCoordinates z) := t.height_nonneg _ hd'
        exact hi (ih (t.height (t.dynkinCoordinates z)).toNat (by omega) z hd' (by omega))
      obtain ⟨e,he'⟩ := t.onLattice_word_exists k Y.obj Y.property w
      obtain ⟨j,hj⟩ := degree_of_proj Y (he' i)
        ((map_ne_zero_iff e e.injective).mpr (Y.obj.p.basis.ne_zero i))
      have hz : z = x := t.dynkinCoordinates.injective
        (hj.symm.trans (hY.2 j (by rw [hj]; exact he)))
      exact congrArg f hz
    by_contra hn
    let s := Finset.univ.filter fun i => f (μ i) ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨i,hi⟩ := hY.1
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [μ,hi] using hn⟩⟩
    have hsum : ∑ i, f (μ i) = (s.card : ℂ) * f x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      unfold s
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : f (μ i) = 0
      · simp [h]
      rw [ite_eq_left h, top i h]
    have he : (s.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
    exact mul_ne_zero he hn (hsum.symm.trans (hprobe Y))

theorem orbit_sums_of_probe_sums (hk : 1 ≤ k) (f : L → ℂ)
    (hprobe : ∀ (Y : t.TypeOneModules k) [Fintype Y.obj.Index],
      ∑ i, f (t.dynkinCoordinates.symm (Y.obj.p.degree i)) = 0)
    (x : L) : ∑ w, f (t.onLattice w x) = 0 := by
  refine t.zero_of_probe_sums k hk (fun z => ∑ w, f (t.onLattice w z)) ?_ ?_ x
  · intro w z
    exact Fintype.sum_equiv (Equiv.mulRight w) _ _ fun _ => rfl
  intro Y _
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun w _ => (t.sum_onLattice k Y.obj Y.property w f).trans (hprobe Y)

/-- Equality on probes implies equality of each individual Weyl orbit sum. -/
theorem orbit_sums_of_probe (hk : 1 ≤ k) (a b : Fin t.rank → ℕ)
    (h : ∀ Y : t.TypeOneModules k, t.probeValue k Y a = t.probeValue k Y b) (x : L) :
    ∑ w, t.probePhase k a (t.onLattice w x) = ∑ w, t.probePhase k b (t.onLattice w x) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine t.orbit_sums_of_probe_sums k hk (fun y => t.probePhase k a y - t.probePhase k b y) ?_ x
  intro Y _
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← t.probeValue_eq, ← t.probeValue_eq, h Y]

end CatLib.WZW.DynkinType
