/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:40 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RepresentationCodegrees

/-! # Formal codegrees without a pivotal structure

Apply the ordinary sector of the spherical cover directly to a
representation of the categorical Grothendieck ring. The marking,
the multiplication table and the double-dual comparison are all
obtained from the fusion category itself.

See Ostrik, *On formal codegrees of fusion categories*, Theorem 1.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory FusionCenter IntrinsicSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- For an irreducible `ρ : K₀(C) → End(V)`, the formal codegree `f`
generates a Galois-invariant ideal and `dim(C) / f` is integral.
Here `dim(C)` uses any family `sᵢ : Xᵢ ≅ Xᵢᘁᘁ` of simple comparisons. -/
theorem representationCodegree_conditions
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsDNumber (representationCodegree ρ) ∧
      IsIntegral ℤ (categoricalDimOfIso ℂ s / representationCodegree ρ) := by
  let d (i : SimpleClass C) := ρ (GrothendieckRing.of i.rep)
  have unit : d (fusionUnitClass ℂ) = 1 := by
    rw [show d _ = ρ _ from rfl, GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),
      GrothendieckRing.of_unit, map_one]
  refine sectorCodegree_conditions s false d unit ?_ irr
  intro i j
  dsimp only [d]
  rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ,
    map_sum]
  simp [fusionMultiplicity]

/-- Every irreducible representation of `K₀(C)` has a d-number as
formal codegree, with no pivot or braiding on the complex fusion category. -/
theorem representationCodegree_isDNumber
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ) :
    IsDNumber (representationCodegree ρ) :=
  (representationCodegree_conditions ρ irr (simpleDoubleDualIso ℂ)).1

end CatLib.InducedUnit
