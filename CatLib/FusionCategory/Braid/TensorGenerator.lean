/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:44:31 +08:00
-/
module

public import CatLib.FusionCategory.Braid.GeneratorComparison
public import CatLib.FusionCategory.Grading.GeneratorIndex

/-! # Braiding comparison on a tensor generator -/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorGenerator
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {X : C} (h : IsTensorGenerator X)

include k h

/-- Every simple is a retract of a standard tensor power of the generator. -/
theorem power_cover (i : SimpleClass C) :
    ∃ n, Nonempty (Retract i.rep (tensorPowerObject X n)) := by
  let := SimpleClass.fintype k C
  let : HasSchurDecomposition C := IsMultifusionCategory.schur k
  obtain ⟨n,hn⟩ := (isTensorGenerator_iff_powerGenerates k X).mp h i
  obtain ⟨f,hf⟩ := (tensorPower_coeff_iff k X i n).mp hn
  obtain ⟨r,hr⟩ := HasSchurDecomposition.exists_retraction_of_simple hf
  exact ⟨n,⟨⟨f,r,hr⟩⟩⟩

/-- The crossing on a tensor generator determines the whole braiding. -/
theorem braiding_ext (b c : BraidedCategory C)
    (cross : (@BraidedCategory.braiding C _ _ b X X).hom =
      (@BraidedCategory.braiding C _ _ c X X).hom) : b = c :=
  braiding_ext_of_levels (k := k) (X := X) (h.power_cover k) b c cross

end CatLib.IsTensorGenerator
