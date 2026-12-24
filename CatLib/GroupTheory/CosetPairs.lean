/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:16:49 +08:00
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Simultaneous translation of two left cosets

The relative element `t⁻¹ * s` identifies the orbits of the diagonal action
on `(G ⧸ H) × (G ⧸ K)` with the double cosets of `H` and `K`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CosetPair
open MulAction

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- The double coset of the relative element of a pair. -/
def relative (p : (G ⧸ H) × (G ⧸ K)) : DoubleCoset.Quotient (H : Set G) K :=
  DoubleCoset.mk H K (p.1.out⁻¹ * p.2.out)

@[simp] theorem relative_mk (t s : G) :
    relative (H := H) (K := K) (t, s) = DoubleCoset.mk H K (t⁻¹ * s) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul H t
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul K s
  change DoubleCoset.mk H K ((QuotientGroup.mk t).out⁻¹ * (QuotientGroup.mk s).out) = _
  rw [ha, hb, mul_inv_rev, mul_assoc, ← mul_assoc t⁻¹, ← mul_assoc, DoubleCoset.mk_mul_mem b]
  exact DoubleCoset.mk_mem_mul (a⁻¹ : H) _

@[simp] theorem relative_smul (g : G) (p : (G ⧸ H) × (G ⧸ K)) :
    relative (g • p) = relative p := by
  obtain ⟨i, j⟩ := p
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective i
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective j
  change relative (H := H) (K := K) (g * t, g * s) = relative (H := H) (K := K) (t, s)
  rw [relative_mk, relative_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem relative_eq_iff (p q : (G ⧸ H) × (G ⧸ K)) :
    relative p = relative q ↔ ∃ g : G, g • p = q := by
  constructor
  · obtain ⟨i, j⟩ := p
    obtain ⟨l, m⟩ := q
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective i
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective j
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective l
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective m
    rw [relative_mk, relative_mk, DoubleCoset.eq]
    rintro ⟨a, ha, b, hb, eq⟩
    let g := u * a * t⁻¹
    have hg : g * s * b = v := by
      rw [← mul_assoc a] at eq
      rw [show g * s * b = u * (a * t⁻¹ * s * b) by simp only [g, mul_assoc],
        ← eq, mul_inv_cancel_left]
    refine ⟨g, Prod.ext ?_ ?_⟩
    · change (↑(g * t) : G ⧸ H) = ↑u
      symm
      exact QuotientGroup.eq.mpr (by simpa [g] using ha)
    · change (↑(g * s) : G ⧸ K) = ↑v
      exact QuotientGroup.eq.mpr (by rw [← hg, inv_mul_cancel_left]; exact hb)
  · rintro ⟨g, rfl⟩
    exact (relative_smul g p).symm

/-- Each double coset is precisely one orbit for the diagonal action. -/
def orbitEquiv (H K : Subgroup G) :
    orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) ≃ DoubleCoset.Quotient (H : Set G) K where
  toFun := Quotient.lift relative (by
    rintro p q ⟨g, rfl⟩
    exact relative_smul g q)
  invFun d := ⟦(↑(1 : G), ↑d.out)⟧
  left_inv o := by
    refine Quotient.inductionOn o fun p => ?_
    apply Quotient.sound
    change ∃ g : G, g • p = ((↑(1 : G) : G ⧸ H), (↑(relative p).out : G ⧸ K))
    rw [← relative_eq_iff, relative_mk, inv_one, one_mul, DoubleCoset.out_eq']
  right_inv d := by
    change relative (H := H) (K := K) ((1 : G), d.out) = d
    rw [relative_mk, inv_one, one_mul, DoubleCoset.out_eq']

/-- The double coset determined by an orbit under a subgroup. -/
def orbitRelative (L : Subgroup G)
    (o : orbitRel.Quotient L ((G ⧸ H) × (G ⧸ K))) : DoubleCoset.Quotient (H : Set G) K :=
  Quotient.lift relative (by
    rintro p q ⟨g, rfl⟩
    exact relative_smul g.val q) o

theorem orbitRelative_out (L : Subgroup G)
    (o : orbitRel.Quotient L ((G ⧸ H) × (G ⧸ K))) : orbitRelative L o = relative o.out := by
  exact congrArg (orbitRelative L) o.out_eq.symm

theorem finite [Finite G] (H K : Subgroup G) : Finite (DoubleCoset.Quotient (H : Set G) K) :=
  Finite.of_surjective (DoubleCoset.mk H K) (fun q => ⟨q.out, DoubleCoset.out_eq' q⟩)

end CatLib.CosetPair
