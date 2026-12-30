/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:07 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Endomorphisms and subobjects in multiplicity one -/

@[expose] public section
namespace CatLib.Semisimple
open CategoryTheory

/-- On each simple summand the two endomorphisms act by scalars. -/
theorem commuting_endomorphisms_of_finrank_le_one (k : Type*) [Field k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] (A : C)
    (ss : IsFiniteSemisimple A) [∀ i : SimpleClass C, FiniteDimensional k (i.rep ⟶ A)]
    (bound : ∀ i : SimpleClass C, Module.finrank k (i.rep ⟶ A) ≤ 1) :
    ∀ f g : A ⟶ A, f ≫ g = g ≫ f := by
  intro f g
  apply Semisimple.map_ext_simple (𝟭 C) ss
  intro i s
  change s ≫ f ≫ g = s ≫ g ≫ f
  by_cases ns : s = 0
  · simp [ns]
  have one := (bound i).antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s,ns⟩)
  have line := (finrank_eq_one_iff_of_nonzero' s ns).mp one
  obtain ⟨a,ea⟩ := line (s ≫ f)
  obtain ⟨b,eb⟩ := line (s ≫ g)
  rw [← Category.assoc,← Category.assoc s g,← ea,← eb,Linear.smul_comp,Linear.smul_comp,
    ← ea,← eb,smul_comm]

/-- If every simple summand of the source occurs in the subobject and
has multiplicity one in the ambient object, every map out of the
source lifts uniquely to that subobject. The ambient object need not
be semisimple. -/
theorem existsUnique_lift_of_finrank_one (k : Type*) [Field k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] {X Y Z : C}
    (ss : IsFiniteSemisimple X) (i : Y ⟶ Z) [Mono i]
    (bound : ∀ (a : SimpleClass C) (t : a.rep ⟶ X), t ≠ 0 →
      (∃ s : a.rep ⟶ Y, s ≠ 0) ∧ Module.finrank k (a.rep ⟶ Z) = 1)
    (j : X ⟶ Z) : ∃! f : X ⟶ Y, f ≫ i = j := by
  have h : j ≫ Limits.cokernel.π i = 0 := by
    apply Semisimple.map_ext_simple (𝟭 C) ss
    intro a t
    change t ≫ j ≫ Limits.cokernel.π i = t ≫ 0
    by_cases ht : t = 0
    · simp [ht]
    obtain ⟨⟨s, hs⟩, one⟩ := bound a t ht
    have nz : s ≫ i ≠ 0 := fun h => hs ((cancel_mono i).mp (by rw [h, Limits.zero_comp]))
    obtain ⟨c, eq⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).mp one (t ≫ j)
    rw [← Category.assoc, ← eq, Linear.smul_comp, Category.assoc,
      Limits.cokernel.condition, Limits.comp_zero, smul_zero, Limits.comp_zero]
  refine ⟨Abelian.monoLift i j h, Abelian.monoLift_comp i j h, ?_⟩
  exact fun f hf => (cancel_mono i).mp (hf.trans (Abelian.monoLift_comp i j h).symm)

end CatLib.Semisimple
