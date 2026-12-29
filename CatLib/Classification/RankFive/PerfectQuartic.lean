/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:15:11 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Exclusion
public import CatLib.Classification.RankFive.PerfectIntegrality
public import CatLib.Classification.RankFive.QuarticSector

/-! # No perfect quartic pseudo-unitary fusion category in rank five

Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§14.1 (pp. 27–28). We use an alternative obstruction. At codegree
`f` of the rational character, reduce the Perron order modulo `f`.
Compare the resulting residues with the integral pairings of the four
conjugates of `D/f`. The joint Fourier direction `(2,1)` bounds their
norm, so the last step is a finite search checked by the Lean kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory IntrinsicSphericalization PerfectQuartic

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A perfect pseudo-unitary fusion category of rank five cannot have
a quartic intrinsic dimension field. -/
theorem perfect_quartic_impossible (rank : Fintype.card (SimpleClass C) = 5)
    (pu : IsPseudoUnitary C) (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : Module.finrank ℚ (dimensionField C) = 4) : False := by
  have irr := perfect_not_weaklyIntegral rank perfect (by omega)
  obtain ⟨χ, -, fixed, f, hf⟩ := quartic_rational rank irr deg
  have four := four_le_ordinary_four rank irr deg χ fixed f hf
  let r : RationalRow C := ⟨rank, irr, deg, χ, fixed, f, four, hf⟩
  exact r.impossible pu perfect

end CatLib.RankFive
