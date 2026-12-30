/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:47:07 +08:00
-/
module

public import CatLib.Classification.RankFive.RepA5.Tensor
public import CatLib.Classification.RankFive.RepA5.Crossing
public import CatLib.FusionCategory.Braid.TensorGenerator

/-! # The unique braiding and ribbon choice on each icosahedral realization -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepA5
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

local notation "R" => IntegralRule.repA5

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

/-- The three crossing signs determine the braiding on all objects. -/
theorem braiding_subsingleton : Subsingleton (BraidedCategory C) := by
  let X := (e 1).rep
  have act (b : BraidedCategory C) (j : Fin 5) (f : (e j).rep ⟶ X ⊗ X) :
      f ≫ (@BraidedCategory.braiding C _ _ b X X).hom =
        (if j = 1 then (-1 : ℂ) else 1) • f := by
    let := b
    exact crossing h j f
  refine ⟨fun b c => (generator h (by decide : (1 : Fin 5) ≠ 0)).braiding_ext ℂ b c ?_⟩
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) (X ⊗ X))
  intro j f
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (act b i f).trans (act c i f).symm

/-- Uniqueness here precedes the quotient by tensor autoequivalences. -/
theorem unique_choices :
    Nonempty (Unique (BraidedCategory C)) ∧ Nonempty (Unique (RibbonChoices C)) :=
  (R).unique_choices h support ((admits_symmetry h).map fun s => s.toBraidedCategory)
    (braiding_subsingleton h)

end CatLib.RankFive.RepA5
