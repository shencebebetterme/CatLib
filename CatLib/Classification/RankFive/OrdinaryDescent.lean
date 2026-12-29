/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:19:33 +08:00
-/
module

public import CatLib.Classification.RankFive.BraidedDescent
public import CatLib.Classification.RankFive.OrdinaryMatrix
public import CatLib.FusionCategory.Sphericalization.PerronRows

/-! # Recovering the ordinary character matrix from a large vacuum orbit -/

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


include nd maximum in
theorem large_orbit_table (rank : Fintype.card (SimpleClass C) = 5)
    (deg : 4 ≤ Module.finrank ℚ (dimensionField C)) :
    Nonempty (PerronRows C) := by
  refine PerronRows.of_almost_transitive ((m).x_injective rank deg) (m).orbit ?_ ?_
  · rw [Finset.card_compl,rank,(m).card_orbit]
    change 5 - Module.finrank ℚ (dimensionField C) ≤ 1
    omega
  intro i hi
  obtain ⟨σ,rfl⟩ := (m).in_orbit.mp hi
  exact ⟨σ,perronMass_action nd σ o⟩

variable (T : PerronRows C)

/-- The complete ordinary matrix has the same Galois permutation as the
signed matrix and recovers the nonnegative integral fusion coefficients. -/
def ordinaryDescent : OrdinaryMatrix (braidedDescent nd γ maximum T.separated e e0) where
  A := Matrix.of (fun i j => T.row (e i) (e j))
  real i j := Complex.conj_eq_iff_re.mp (T.row_real _ _)
  mem i j := T.row_mem nd _ _
  pos j := by rw [Matrix.of_apply,e0,T.row_vacuum,Complex.ofReal_re]; exact fusionFPDim_rep_pos _ _
  unit i := by rw [Matrix.of_apply,e0,T.row_unit]

  weight j := by
    change T.row (e 0) (e j) ^ 2 = (perronMass C (e j) : ℂ) / perronMass C (e 0)
    rw [e0,T.row_vacuum,← Complex.ofReal_div,perronMass_quotient,Complex.ofReal_pow]
  action σ i j := by
    change σ (T.row (e i) (e j)) = T.row (e ((m).renumber e σ i)) (e j)
    rw [MassProfile.renumber_apply,T.row_action nd]
    rfl
  integral i j := T.row_integral _ _
  square i := (e.sum_comp (fun j => T.row (e i) j ^ 2)).trans (T.row_square _)
  orthogonal i j ne := (e.sum_comp (fun t => T.row (e i) t * T.row (e j) t)).trans
    (T.row_orth (e.injective.ne ne))
  fusion a b c := by
    obtain ⟨n,h⟩ := T.row_triple (e a) (e b) (e c)
    exact ⟨n,(e.sum_comp (fun i => (perronMass C i : ℂ) * T.row i (e a) *
      T.row i (e b) * T.row i (e c))).trans h⟩

end CatLib.RankFive
