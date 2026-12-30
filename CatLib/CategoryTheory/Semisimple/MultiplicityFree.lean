/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:07 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Endomorphisms of a multiplicity-free semisimple object -/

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

end CatLib.Semisimple
