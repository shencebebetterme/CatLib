/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:06:51 +08:00
-/
module

public import CatLib.Classification.RankFive.MassOrbit
public import CatLib.Classification.RankFive.TraceDescent
import Mathlib.Data.Fintype.Perm

/-! # Descent for unit orbits of degree at most three -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

namespace MassProfile
variable {ι : Type*} [Fintype ι] (m : MassProfile ι)


theorem one_orbit (deg : Module.finrank ℚ m.K = 1) : 1 ≤ m.a m.unit := by
  have one : m.orbit = {m.unit} := by
    apply Eq.symm
    exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr m.unit_mem)
      (by rw [m.card_orbit,deg,Finset.card_singleton])
  simpa [one] using m.ratio_product m.orbit_stable

variable {k : ℕ} (e : Fin k ≃ m.orbit)

omit [Fintype ι] in
theorem restricted_power {s : Finset ι} {k : ℕ}
    (e : Fin k ≃ s) (p : Equiv.Perm ι) (h : ∀ i, i ∈ s ↔ p i ∈ s) (n : ℕ)
:
    ∀ i, (e (((e.symm.permCongr (p.subtypeEquiv h)) ^ n) i)).val = (p ^ n) (e i).val := by
  let r := e.symm.permCongr (p.subtypeEquiv h)
  have act (i : Fin k) : (e (r i)).val = p (e i).val := by
    rw [show r i = _ from Equiv.permCongr_apply _ _ _,Equiv.symm_symm,e.apply_symm_apply]
    rfl
  have step (d : ℕ) (i : Fin k) : (e ((r ^ d) i)).val = (p ^ d) (e i).val := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,act,ih]

  exact step n

/-- Galois permutations in a numbering of the unit orbit. -/
def shift (σ : G) : Equiv.Perm (Fin k) :=
  e.symm.permCongr ((m.π σ).subtypeEquiv (m.orbit_stable σ))

theorem shift_apply (σ : G) (i : Fin k) :
    (e (m.shift e σ i)).val = m.π σ (e i).val := by
  rw [shift,Equiv.permCongr_apply,Equiv.symm_symm,e.apply_symm_apply]
  rfl


theorem shift_order (deg : Module.finrank ℚ m.K = k) (σ : G) :
    m.shift e σ ^ k = 1 := by
  have power := restricted_power e _ (m.orbit_stable σ)
  exact Equiv.ext fun i => e.injective (Subtype.ext ((power k i).trans
    (m.π_pow_on_orbit deg σ (e i).property)))

private theorem shift_short (hk : k = 2 ∨ k = 3) :
    ∀ (j : Fin k) (p q : Equiv.Perm (Fin k)), p ^ k = 1 → q ^ k = 1 → p j = q j → p = q := by
  rcases hk with rfl | rfl <;> decide +kernel

private theorem shift_full (hk : k = 2 ∨ k = 3) :
    ∀ (j : Fin k) (p : Equiv.Perm (Fin k)), p ^ k = 1 → p j ≠ j →
      ∀ i, i = j ∨ i = p j ∨ i = p (p j) := by
  rcases hk with rfl | rfl <;> decide +kernel


variable [NeZero k] (e0 : (e 0).val = m.unit)
    (deg : Module.finrank ℚ m.K = k) (hk : k = 2 ∨ k = 3)

include e0 in
theorem shift_onto (i : Fin k) : ∃ σ, m.shift e σ 0 = i := by
  obtain ⟨σ,t⟩ := m.in_orbit.mp (e i).property
  exact ⟨σ,e.injective (Subtype.ext (by rw [m.shift_apply,e0,t]))⟩

include e0 deg hk in
theorem ratio_strict (lt : m.a m.unit < 1) {i : Fin k} (ne : i ≠ 0) :
    m.a m.unit < m.a (e i).val := by
  refine (m.amin _).lt_of_ne ?_
  intro eq
  change m.a m.unit = m.a (e i).val at eq
  obtain ⟨σ,rfl⟩ := m.shift_onto e e0 i
  have b := congrArg (fun z : ℝ => σ (z : ℂ)) eq
  change σ (m.a m.unit : ℂ) = σ (m.a (e (m.shift e σ 0)).val : ℂ) at b
  rw [m.aaction,m.aaction,← e0,← m.shift_apply,← m.shift_apply,Complex.ofReal_inj] at b

  have every (j : ι) (hj : j ∈ m.orbit) : m.a j < 1 := by
    obtain ⟨u,h⟩ := e.surjective ⟨j,hj⟩
    rw [← show (e u).val = j from congrArg Subtype.val h]
    rcases shift_full hk 0 _ (m.shift_order e deg σ) ne u with rfl|rfl|rfl
    · rwa [e0]
    · rwa [← eq]
    · rwa [← b,← eq]
  exact (not_lt_of_ge (m.ratio_sum m.orbit_stable))
    (Finset.sum_lt_sum_of_nonempty ⟨m.unit,m.unit_mem⟩ every)


include deg hk in
theorem of_fixed_complement
    (fixed : ∀ (σ : G) i, i ∈ m.orbitᶜ → m.q (m.π σ i) = m.q i) :
    1 ≤ m.a m.unit := by
  let u : m.orbit := ⟨m.unit,m.unit_mem⟩
  let w := Fintype.equivFinOfCardEq (show Fintype.card m.orbit = k by
    rw [Fintype.card_coe,m.card_orbit,deg])
  let r := (Equiv.swap 0 (w u)).trans w.symm
  have r0 : (r 0).val = m.unit := by
    rw [show r 0 = w.symm (Equiv.swap 0 (w u) 0) from rfl,Equiv.swap_apply_left,w.symm_apply_apply]
  have add (f : ι → ℝ) : ∑ i, f (r i).val = ∑ i ∈ m.orbit, f i :=
    (r.sum_comp (fun i => f i.val)).trans (m.orbit.sum_subtype (fun _ => Iff.rfl) f).symm
  rw [← r0]
  refine dimension_descent (fun i => m.q (r i).val) (fun i => m.a (r i).val) hk
    (fun i => m.qpos _) ?_ (fun i => m.apos _) ?_ ?_ ?_ ?_ ?_

  · intro i
    obtain ⟨σ,g⟩ := m.in_orbit.mp (r i).property
    rw [r0,← g]
    exact m.qmin σ
  · intro i
    rw [r0]
    exact m.amin _
  · rw [r0]
    exact fun lt _ => m.ratio_strict r r0 deg hk lt
  · refine (m.ratio_product m.orbit_stable).trans_eq ?_
    rw [m.orbit.prod_subtype (fun _ => Iff.rfl)]
    exact (r.prod_comp (fun i => m.a i.val)).symm
  · exact ((add (fun i => m.q i * m.a i)).le.trans
      (m.orbit_inequalities fixed).1).trans_eq (add m.q).symm
  · intro p hp
    obtain ⟨σ,g⟩ := m.shift_onto r r0 (p 0)
    rw [← shift_short hk 0 _ p (m.shift_order r deg σ) hp g]
    simp_rw [m.shift_apply]
    exact ((add (fun i => m.q i * m.a i)).le.trans
      ((m.orbit_inequalities fixed).2 σ)).trans_eq
        (add (fun i => m.q (m.π σ i) * m.a i)).symm

end MassProfile
end CatLib.RankFive
