/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:20:54 +08:00
-/
module

public import CatLib.Classification.Modular.EtaleOrbits
public import CatLib.Classification.Modular.ToricRibbonRows

/-! # Numbers of braided and ribbon orbits of étale algebra classes

There is one orbit exactly in the completely anisotropic case. The
vacuum and all proper algebras give two orbits otherwise, except for
the three separate orbits of the mixed-sign toric ribbon.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure.IsModular
open CategoryTheory LowRankPointed
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

private theorem orbit_count_of_vacuum {G : Type*} [Group G]
    [MulAction G (CondensableAlgebraClass ℂ C)]
    (h : ∀ x y : CondensableAlgebraClass ℂ C, y ∈ MulAction.orbit G x ↔ (x = ⊥ ↔ y = ⊥)) :
    Nat.card (MulAction.orbitRel.Quotient G (CondensableAlgebraClass ℂ C)) =
      if IsCompletelyAnisotropic ℂ C then 1 else 2 := by
  let f := Quotient.mk (MulAction.orbitRel G (CondensableAlgebraClass ℂ C))
  have eq (x y) : f x = f y ↔ (y = ⊥ ↔ x = ⊥) := by
    rw [Quotient.eq, MulAction.orbitRel_apply, h]
  split
  · next a =>
    let := completelyAnisotropic_iff_subsingleton.mp a
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨f ⊥⟩⟩
  · next a =>
    obtain ⟨x, hx⟩ : ∃ x : CondensableAlgebraClass ℂ C, x ≠ ⊥ := by
      by_contra! b
      exact a (completelyAnisotropic_iff_subsingleton.mpr
        ⟨fun x y => (b x).trans (b y).symm⟩)
    refine (Nat.card_eq_two_iff' (f ⊥)).mpr ⟨f x, fun u => hx ((eq _ _).mp u |>.mp rfl), ?_⟩
    intro q
    refine Quotient.inductionOn q ?_
    intro y hy
    have ne : y ≠ ⊥ := fun u => hy (congrArg f u)
    exact (eq y x).mpr (iff_of_false hx ne)

variable {r : RibbonStructure C} (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)
include m lo hi

theorem card_braided_condensable_orbits :
    Nat.card (MulAction.orbitRel.Quotient (BraidedAutEquivClass ℂ C)
      (CondensableAlgebraClass ℂ C)) = if IsCompletelyAnisotropic ℂ C then 1 else 2 :=
  orbit_count_of_vacuum (m.braided_condensable_orbit lo hi)

theorem card_ribbon_condensable_orbits :
    Nat.card (MulAction.orbitRel.Quotient (r.autoSubgroup ℂ)
      (CondensableAlgebraClass ℂ C)) =
      if (Toric.ribbonLabel 1).ribbon.EquivalentOver ℂ r then 3
      else if IsCompletelyAnisotropic ℂ C then 1 else 2 := by
  split
  · next mix =>
    obtain ⟨E, h⟩ := (Toric.mixed_iff r).mp mix
    have one := (Nat.card_eq_one_iff_unique.mp (Toric.card_ribbon_of_ne E r h)).1
    let f := Quotient.mk (MulAction.orbitRel (r.autoSubgroup ℂ) (CondensableAlgebraClass ℂ C))
    have inj : Function.Injective f := by
      intro x y e
      obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact e))
      rw [one.elim a 1, one_smul] at ha
      exact ha.symm
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, Quotient.mk_surjective⟩).symm).trans
      ((m.card_etale_eq_three_iff lo hi).mpr ⟨E⟩)
  · next n =>
    apply orbit_count_of_vacuum
    intro x y
    rw [m.ribbon_condensable_orbit lo hi]
    refine and_iff_left_of_imp ?_
    intro b
    by_cases eq : x = y
    · rw [eq]
    have hx : x ≠ ⊥ := fun u => eq (u.trans (b.mp u).symm)
    obtain ⟨E, w⟩ := m.distinct_proper_condensables lo hi hx (mt b.mpr hx) eq
    have t := (Toric.exchange_preserves_iff_trivialTwist E r).mp
      ((Toric.exchange_preserves_iff E r).mpr
        (by_contra fun u => n ((Toric.mixed_iff r).mpr ⟨E, u⟩)))
    rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact t
    · exact t.symm

end CatLib.RibbonStructure.IsModular
