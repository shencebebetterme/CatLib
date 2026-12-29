/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:18:33 +08:00
-/
module

public import CatLib.Classification.Modular.ToricAction

/-! # Orbits of connected étale algebras through rank five

A braided autoequivalence can exchange any two proper algebra classes.
For a prescribed ribbon the sole additional obstruction is whether
the twist acts trivially on the underlying algebra object. Both
statements concern actual tensor equivalences of the fixed category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure.IsModular
open CategoryTheory LowRankPointed CondensableAlgebraClass
open Label (toric)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)
    {x y : CondensableAlgebraClass ℂ C}
include m lo hi

/-- The only pair of distinct proper classes consists of the two
toric Lagrangians, in one of the two orders. -/
theorem distinct_proper_condensables (hx : x ≠ ⊥) (hy : y ≠ ⊥) (hne : x ≠ y) :
    ∃ E : LinearBraidedEquivalence ℂ toric.Model C,
      (x = Toric.electric E ∧ y = Toric.magnetic E) ∨
      (x = Toric.magnetic E ∧ y = Toric.electric E) := by
  rcases m.etale_classification lo hi with ⟨h, _⟩ | ⟨_, ⟨E⟩⟩ | ⟨h, _⟩
  · exact (hne ((Nat.card_eq_one_iff_unique.mp h).1.elim _ _)).elim
  · refine ⟨E, ?_⟩
    rcases (Toric.classes E x).resolve_left hx with rfl | rfl <;>
      rcases (Toric.classes E y).resolve_left hy with rfl | rfl <;>
      first | exact (hne rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  · have u := (Nat.card_eq_two_iff' (⊥ : CondensableAlgebraClass ℂ C)).mp h
    exact (hne (u.unique hx hy)).elim

/-- The underlying object already determines the algebra up to algebra
isomorphism, even though the multiplicities forget its multiplication. -/
theorem condensable_ext (h : ∀ i, x.multiplicity i = y.multiplicity i) : x = y := by
  have d := fpDim_eq_of_multiplicity_eq h
  by_contra ne
  have hx : x ≠ ⊥ := by
    rintro rfl
    exact (strictMono_fpDim (bot_lt_iff_ne_bot.mpr (Ne.symm ne))).ne d
  have hy : y ≠ ⊥ := by
    rintro rfl
    exact (strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)).ne d.symm
  obtain ⟨E, _⟩ := m.distinct_proper_condensables lo hi hx hy ne
  obtain ⟨u, rfl⟩ := (toric.etaleEquiv E).surjective x
  apply ne
  apply (toric.etaleEquiv_iff_multiplicity E u y).mpr
  intro g
  rw [← h]
  exact (toric.etaleEquiv_iff_multiplicity E u _).mp rfl g

/-- A simultaneous exchange, with the precise twist condition on
the same functor that exchanges the two classes. -/
theorem condensable_exchange (b : x = ⊥ ↔ y = ⊥) :
    ∃ F : LinearBraidedEquivalence ℂ C C,
      F.condensableClasses x = y ∧ F.condensableClasses y = x ∧
      (TensorCategory.PreservesTwist F.equiv.functor r.θ r.θ ↔
        (x.TrivialTwist r ↔ y.TrivialTwist r)) := by
  by_cases h : x = y
  · subst y
    exact ⟨.refl, LinearBraidedEquivalence.refl_condensableClasses _,
      LinearBraidedEquivalence.refl_condensableClasses _,
      ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩⟩
  have hx : x ≠ ⊥ := fun u => h (u.trans (b.mp u).symm)
  obtain ⟨E, e⟩ := m.distinct_proper_condensables lo hi hx (mt b.mpr hx) h
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Toric.exchange E, Toric.exchange_electric E, Toric.exchange_magnetic E,
      Toric.exchange_preserves_iff_trivialTwist E r⟩
  · exact ⟨Toric.exchange E, Toric.exchange_magnetic E, Toric.exchange_electric E,
      (Toric.exchange_preserves_iff_trivialTwist E r).trans (iff_comm)⟩

theorem braided_condensable_orbit (x y : CondensableAlgebraClass ℂ C) :
    y ∈ MulAction.orbit (BraidedAutEquivClass ℂ C) x ↔ (x = ⊥ ↔ y = ⊥) := by
  rw [BraidedAutEquivClass.mem_condensable_orbit]
  constructor
  · rintro ⟨F, rfl⟩
    exact F.condensableClasses.injective.eq_iff.symm.trans
      (by rw [F.condensableClasses.map_bot])
  · intro h
    obtain ⟨F, f, _⟩ := m.condensable_exchange lo hi h
    exact ⟨F, f⟩

theorem ribbon_condensable_orbit (x y : CondensableAlgebraClass ℂ C) :
    y ∈ MulAction.orbit (r.autoSubgroup ℂ) x ↔
      (x = ⊥ ↔ y = ⊥) ∧ (x.TrivialTwist r ↔ y.TrivialTwist r) := by
  rw [r.mem_condensable_orbit]
  constructor
  · rintro ⟨F, t, rfl⟩
    exact ⟨(m.braided_condensable_orbit lo hi _ _).mp
      ((BraidedAutEquivClass.mem_condensable_orbit _ _).mpr ⟨F, rfl⟩),
      (trivialTwist_map F t x).symm⟩
  · rintro ⟨b, u⟩
    obtain ⟨F, f, _, t⟩ := m.condensable_exchange lo hi b
    exact ⟨F, t.mpr u, f⟩

/-- The kernel is trivial on the toric code and the whole group on
each other low-rank category. -/
theorem condensable_kernel (a : BraidedAutEquivClass ℂ C) :
    (∀ x : CondensableAlgebraClass ℂ C, a • x = x) ↔
      (Nat.card (CondensableAlgebraClass ℂ C) = 3 → a = 1) := by
  constructor
  · intro h c
    obtain ⟨E⟩ := (m.card_etale_eq_three_iff lo hi).mp c
    exact Toric.faithful_electric E ((h _).trans (one_smul _ _).symm)
  · intro h x
    by_contra ne
    have hx : x ≠ ⊥ := by
      rintro rfl
      exact ne a.smul_condensable_bot
    have hy : a • x ≠ ⊥ := mt ((m.braided_condensable_orbit lo hi _ _).mp
      (MulAction.mem_orbit_iff.mpr ⟨a, rfl⟩)).mpr hx
    obtain ⟨E, _⟩ := m.distinct_proper_condensables lo hi hy hx ne
    have one := h ((m.card_etale_eq_three_iff lo hi).mpr ⟨E⟩)
    exact ne (by rw [one, one_smul])

theorem ribbon_condensable_kernel (a : r.autoSubgroup ℂ) :
    (∀ x : CondensableAlgebraClass ℂ C, a • x = x) ↔
      (Nat.card (CondensableAlgebraClass ℂ C) = 3 → a = 1) :=
  (m.condensable_kernel lo hi a.val).trans
    (forall_congr' fun _ => ⟨fun u => Subtype.ext u, fun u => congrArg Subtype.val u⟩)

end CatLib.RibbonStructure.IsModular
