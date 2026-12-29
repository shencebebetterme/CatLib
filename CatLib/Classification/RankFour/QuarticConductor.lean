/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairSpherical
public import CatLib.Classification.RankFour.QuarticPrimitiveRatio
public import CatLib.Classification.RankFour.QuarticConductorDescent

/-! # The quartic branch of §3.5 under the signed conductor estimate

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open CatLib.RankFour.QuarticDescent
open scoped IntermediateField Classical

/-- The three squared Fourier bounds supplied by (3.8), together with
Dirichlet characters giving their conductors. The permutation orders the
embeddings as a cyclic or Klein group and fixes the distinguished embedding. -/
structure QuarticSignedConductorEstimate (q : Fin 4 → ℝ) where
  embedding : Equiv.Perm (Fin 4)
  identity : embedding 0=0
  cyclic : Bool
  N : ℕ
  nonzero : NeZero N
  χ : Fin 3 → DirichletCharacter ℂ N
  even : ∀ j,(χ j).Even
  nontrivial : ∀ j, ∃ u,(χ j).toUnitHom u≠1
  fourthOrder : cyclic=true → ∀ j : Fin 3,j≠0 →
    (∀ u,((χ j).toUnitHom u)^4=1) ∧ ∃ u,((χ j).toUnitHom u)^2≠1
  estimate : ∀ j,fourierSquares cyclic (q ∘ embedding) j≤((χ j).conductor.gcd 4:ℝ)/(χ j).conductor

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- For an actual quartic reciprocal orbit the signed conductor estimate
alone contradicts its positive normalized weights. -/
theorem quartic_orbit_excluded (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=4)
    {v w : ℝ} (A : QuarticReciprocalOrbit (fusionGlobalFPDim (C:=C) ℂ)
      (signedSquaredDimension sd) (signedDimensionField sd) v w)
    (S : QuarticSignedConductorEstimate A.q) : False := by
  let := S.nonzero
  exact quartic_dirichlet_obstruction sd e A degree (QuarticPrimitive.ratio_injective sd e hu A)
    S.embedding S.identity S.cyclic S.χ S.even S.nontrivial S.fourthOrder S.estimate

/-- The quartic case of Theorem 3.1 follows from (3.8), with its entire
arithmetic descent, independently of the older dimension-cutoff census. -/
theorem spherical_of_quartic_signed_conductors (rank : Fintype.card (SimpleClass C)=4)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=4)
    (conductor : ∀ (sd : SelfDualSimples C) {v w : ℝ} (A : QuarticReciprocalOrbit
      (fusionGlobalFPDim (C:=C) ℂ) (signedSquaredDimension sd) (signedDimensionField sd) v w),
      Nonempty (QuarticSignedConductorEstimate A.q)) :
    AdmitsSphericalStructure C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_contra ns
    obtain ⟨e,hu,_⟩ := category_number_duality ℂ rank
    obtain ⟨A⟩ := exists_quartic_reciprocal_orbit sd e hu degree ns
    exact quartic_orbit_excluded sd e hu degree A (conductor sd A).some
  exact spherical_of_not_selfDualSimples rank sd

end CatLib.RankFour
