/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:22:57 +08:00
-/
module

public import CatLib.Classification.RankFive.GradedSpherical
public import CatLib.Classification.RankFive.Quintic
public import CatLib.Classification.RankFive.QuarticCategory
public import CatLib.Classification.RankFive.TwoPairs

/-!
# Sphericality of nondegenerate braided categories of rank five

We use the dimension descent strategy of S. Palcoux, *Grothendieck rings
of complex fusion categories: rank 5*, §§3–6 (Hexagon 2611.00986v3).
Here a nondegenerate braiding numbers both systems of weights directly
from central paired lifts. The quadratic and quartic branches use the
resulting signed matrix and ordinary character orthogonality. No twist,
pivotal structure or table identification is part of the input.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
local notation "F" => fusionGlobalFPDim (C := C) ℂ

open IntermediateField
open scoped IntermediateField
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "o" => (fusionUnitClass (C := C) ℂ)
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois

variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]
    (γ : G) (maximum : ∀ σ : G, (σ (signedGlobal C)).re ≤ (γ (signedGlobal C)).re)
    [Subsingleton (Skeleton C)ˣ]

local notation "m" => braidedProfile nd γ maximum
variable (sep : SeparatedMasses C) (e : Fin 5 ≃ SimpleClass C) (e0 : e 0 = fusionUnitClass ℂ)

variable (rank : Fintype.card (SimpleClass C) = 5)

include rank in
private theorem quadratic_bound (deg : Module.finrank ℚ (dimensionField C) = 2) :
    1 ≤ (m).a (m).unit := by
  by_contra! lt
  obtain ⟨h,r,σ,h0,move,mass⟩ := (m).quadratic_rows rank deg lt
  have distinct := separatedMasses_of_profile nd γ maximum h
  let d := braidedDescent nd γ maximum distinct r h0
  let : FiniteDimensional ℚ d.K := dimensionField_finite C
  refine d.twoPairs_false deg σ ?_ ?_ mass
  · exact Equiv.ext fun j => r.injective (((m).renumber_apply r σ j).trans (move j))
  · change (m).a (r 0) < 1
    rwa [h0]


include nd maximum rank in
private theorem quartic_absurd (deg : Module.finrank ℚ (dimensionField C) = 4) :
    False := by
  obtain ⟨T⟩ := large_orbit_table nd γ maximum rank deg.ge
  obtain ⟨r,h0,fixed,full⟩ := (m).quartic_rows rank deg
  let M := ordinaryDescent nd γ maximum r h0 T
  refine M.no_quartic (C := C) ?_ ?_ rfl ?_ deg
  · intro σ
    exact r.injective (((m).renumber_apply r σ 4).trans (fixed σ))
  · intro i hi
    obtain ⟨σ,hσ⟩ := (m).in_orbit.mp (full i hi)
    refine ⟨σ,r.injective (((m).renumber_apply r σ 0).trans ?_)⟩
    rwa [h0]
  · change perronMass C (r 0) = _
    rw [h0]
    exact perronMass_vacuum

include nd maximum rank in
private theorem no_deficit
    (deficit : ∀ σ : G, (σ (signedGlobal C)).re < (F)) : False := by
  have lt : (m).a (m).unit < 1 := by
    change perronMass C o / (γ (signedMass C o)).re < 1
    rw [mass_ratio_vacuum,div_lt_one perronGlobal_pos]
    exact deficit γ
  have lo : 0 < Module.finrank ℚ (dimensionField C) := Module.finrank_pos
  have hi := dimensionField_degree_le_rank C
  rw [rank] at hi

  let n := Module.finrank ℚ (dimensionField C)
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with deg|deg|deg|deg|deg
  · exact lt.not_ge ((m).one_orbit deg)
  · exact lt.not_ge (quadratic_bound nd γ maximum rank deg)
  · exact lt.not_ge ((m).cubic rank deg)
  · exact quartic_absurd nd γ maximum rank deg
  · obtain ⟨T⟩ := large_orbit_table nd γ maximum rank (by change 4 ≤ n; omega)
    obtain ⟨r,h0⟩ := (m).numbering rank
    obtain ⟨σ,eq⟩ := quintic_conjugate nd γ maximum r h0 T deg
    exact (deficit σ).ne (congrArg Complex.re eq)


end CatLib.RankFive

namespace CatLib.RankFive
open CategoryTheory IntrinsicSphericalization FusionCenter
open scoped CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Every nondegenerate braided complex fusion category of rank five admits
a spherical structure, and a scalar conjugate is pseudo-unitary. -/
theorem spherical_and_pseudoUnitary_of_nondegenerate
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (nd : IsMugerNondegenerate C)
    (rank : Nat.card (SimpleClass C) = 5) :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C := by
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card] at rank
  by_cases inv : Nontrivial (Skeleton C)ˣ
  · have pu := pseudoUnitary_of_weaklyIntegral (weaklyIntegral_of_units rank nd)
    refine ⟨spherical_of_pseudoUnitary pu, 1, ?_⟩
    obtain ⟨s,h⟩ := pu
    exact pseudoUnitary_conjugate_of_dimension 1 s h
  let := not_nontrivial_iff_subsingleton.mp inv
  let s := simpleDoubleDualIso (C := C) ℂ
  rcases pseudoUnitary_or_maximal_conjugate s with win|⟨γ,h⟩
  · exact win
  let := SimpleClass.fintype ℂ (BalancedCover.Cover C)
  simp_rw [← signedGlobal_eq] at h
  exact (no_deficit nd γ (fun σ => (h σ).1) rank (fun σ => (h σ).2)).elim

end CatLib.RankFive
