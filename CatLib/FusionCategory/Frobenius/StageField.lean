/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:39:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterObstruction
public import CatLib.FusionCategory.Frobenius.SubcategoryRows
public import CatLib.FusionCategory.Dimension.SphericalPerronField

/-! # Every positive adjoint stage has the same dimension field -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x : SimpleClass C}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)

local notation "e₀" => fusionUnitClass (C := C) ℂ
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "f" => Perron.f
open IntermediateField
open scoped IntermediateField


include hs in
theorem subcategory_fp (S : ClosedSimpleClasses ℂ C) :
    (S.fpDim : ℂ) ∈ dimField {i | S.mem i} := by
  let := SimpleClass.fintype ℂ S.Category
  let K := dimField {i | S.mem i}
  apply globalFPDim_mem_sphericalDimensionField (p.restrict S.property.ι)
    (hs.restrict S.property.ι) K.toSubfield
  intro i
  have iso : pivotalDimension ℂ p (S.simpleEquiv i).val.rep =
      pivotalDimension ℂ p (S.property.ι.obj i.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p (S.underlyingRepIso i))
  rw [subcategory_dimension,← iso]
  exact (field_mem (closed_labels S)).mpr (pivotal_mem p hs (S.simpleEquiv i).property)

include hs in
theorem global_in_dimField (n : ℕ) : (F) ∈ dimField (T n) := by
  let S := ClosedSimpleClasses.generated ℂ (T n)
  have stage : T n = {i | S.mem i} := Set.Subset.antisymm
    (fun _ hi => BasedRingData.Generated.of_mem hi)
    ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
  have sum : (∑ i : I, f i ^ 2) = (orbitIndex (B) (e₀) n : ℝ) * S.fpDim := by
    have eq := index_mass (fusionBasedRingData_isFusion (C := C) ℂ).2 Perron.fp_weights (e₀) n
    change _ = _ * mass f (piece C n (e₀)) at eq
    rw [unit_piece,stage] at eq
    rw [S.fpDim_eq_sum]
    exact eq
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl I)]
  change ((∑ i : I, f i ^ 2 : ℝ) : ℂ) ∈ dimField (T n)
  rw [sum,Complex.ofReal_mul,Complex.ofReal_natCast,stage]
  exact (dimField {i | S.mem i}).mul_mem (IntermediateField.natCast_mem _ _) (subcategory_fp p hs S)

include hs in
theorem field_eq_global (n : ℕ) : dimField (T (n+1)) = ℚ⟮(F)⟯ :=
  le_antisymm (adjoint_field p hs n) (adjoin_simple_le_iff.mpr (global_in_dimField p hs _))

include hs in
theorem orbit_degree_global (n : ℕ) (x : I) :
    finrank ℚ (orbitSpan (n+1) x) = finrank ℚ ℚ⟮(F)⟯ := by
  rw [stage_eq p hs,← field_degree (closed_stage (B) _),field_eq_global p hs]


include hs in
theorem global_of_short_stage
    (short : (univ.filter (· ∈ piece C (n+1) x)).card < 2 * finrank ℚ ℚ⟮(F)⟯) :
    GlobalConjugacy C := by
  rw [← orbit_degree_global p hs n x] at short
  exact global_of_below_double p hs short

include hs in
theorem global_of_short_rank
    (small : Fintype.card I < 2 * finrank ℚ ℚ⟮(F)⟯ * orbitCount C (n+1)) :
    GlobalConjugacy C := by
  by_contra no
  apply small.not_ge
  apply orbit_card_bound
  exact fun i => le_of_not_gt fun lt => no (global_of_short_stage p hs (x := i) (n := n) lt)

end OrbitDegree
end CatLib.Frobenius.Tower
