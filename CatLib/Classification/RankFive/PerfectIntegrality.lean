/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:48:22 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectGenerators
public import CatLib.FusionCategory.Dimension.IntegralGenerator

/-!
# Perfect weakly integral categories in rank five

The integral simple supplied by weak integrality generates the category
in perfect rank five. The irrationality test in the same rank consequently
rules out weak integrality in every degree greater than one.
See S. Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§§9.1 and 11.1, pp. 17–21.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory IntrinsicSphericalization
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)
include rank

/-- In the absence of nontrivial invertibles, the integral subcategory
of a weakly integral category of rank five is the entire category. -/
theorem integral_of_perfect_weak (wi : IsWeaklyIntegralFusion (C := C) ℂ)
    (perfect : Subsingleton (Skeleton C)ˣ) : IsIntegralFusion (C := C) ℂ := by
  obtain ⟨i,hi,mem⟩ := wi.exists_integral_nonunit ℂ (by omega)
  have top := perfect_closed rank perfect (integralClasses ℂ C) i hi mem
  intro X
  apply (integralClasses_iff ℂ X).mp
  rw [top]
  exact fun _ _ => trivial

/-- The intrinsic dimension field detects failure of weak integrality in
perfect rank five. This requires no initial pivotal structure or positivity. -/
theorem perfect_not_weaklyIntegral (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : 2 ≤ Module.finrank ℚ (dimensionField C)) :
    ¬ IsWeaklyIntegralFusion (C := C) ℂ :=
  not_weaklyIntegral_of_irrational_nonunits ℂ (by omega)
    (perfect_irrational_of_degree rank perfect deg)

end CatLib.RankFive
