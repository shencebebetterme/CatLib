/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:20:55 +08:00
-/
module

public import CatLib.TensorCategory.Recoupling.HomCoordinates
public import CatLib.FusionCategory.FusionChannels.Gauge
public import CatLib.FusionCategory.FusionChannels.Braiding
public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.FusionCategory.Deformation.FiniteSymbols
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.FusionMultiplicity.Unitary

/-! # Fusion spaces, recoupling and braiding matrices

The first constructions read coordinates from morphisms. The remaining
ones start with fusion rules and coherence data on graded vector spaces.
-/

/-! ## Coordinates of isomorphisms -/

-- For `e : X ≅ Y`, precomposition by `e.inv` takes `X ⟶ D` to `Y ⟶ D`.
-- Coordinates in chosen bases turn composition into matrix multiplication.
#check CatLib.Recoupling.homMatrix
#check CatLib.Recoupling.homMatrix_trans

-- Taking `e = β_ X Y` gives the R-matrix. The two categorical hexagons
-- give matrix identities in the corresponding Hom spaces.
#check CatLib.Recoupling.rMatrix
#check CatLib.Recoupling.homMatrix_hexagon_forward
#check CatLib.Recoupling.homMatrix_hexagon_reverse

/-! ## Multiplicity-free rules and gauge changes -/

-- An F-symbol uses four external labels and two intermediate labels.
-- Rescaling the trivalent vertices by units preserves the pentagon in both directions.
#check CatLib.Recoupling.FSymbol
#check CatLib.Recoupling.SatisfiesPentagon
#check CatLib.Recoupling.gaugeTransform
#check CatLib.Recoupling.gaugeTransform_iff

-- Boolean channels specify which simples occur. Recoupling gives the
-- associator on graded spaces, and the pentagon persists under a gauge change.
#check CatLib.FusionChannels
#check CatLib.FusionChannels.Recoupling
#check CatLib.FusionChannels.associator_pentagon
#check CatLib.FusionChannels.Recoupling.pentagon_gauge

-- Compatible crossings give a braiding. Numbering the homogeneous lines
-- recovers the original table with entries in `{0, 1}`.
#check CatLib.FusionChannels.Recoupling.braided
#check CatLib.recoupling_categoryTable

/-! ## Fusion with multiplicities -/

-- For rules `N`, each allowed index of `N.Slot a b c` supplies one copy
-- of the line `c` in the tensor product of the lines `a` and `b`.
#check CatLib.FusionMultiplicity.Rules
#check CatLib.FusionMultiplicity.Rules.Slot
#check CatLib.FusionMultiplicity.Rules.line_multiplicity

-- A path records an intermediate label and two multiplicity indices.
-- The F-matrices are inverse changes of basis between the two path spaces.
#check CatLib.FusionMultiplicity.Path
#check CatLib.FusionMultiplicity.Rules.Recoupling
#check CatLib.FusionMultiplicity.Rules.Recoupling.fMatrix
#check CatLib.FusionMultiplicity.Rules.Recoupling.fMatrix_mul_invFMatrix
#check CatLib.FusionMultiplicity.Rules.Recoupling.card_leftPath_eq_card_rightPath

-- Braiding symbols include inverse R-matrices and the two indexed hexagons.
-- The spaces for `a ⊗ b` and `b ⊗ a` have equal multiplicity at `c`.
#check CatLib.FusionMultiplicity.Rules.BraidingSymbols
#check CatLib.FusionMultiplicity.Rules.BraidingSymbols.card_slot_swap

-- The numbered category table counts slots. Normalized weights satisfying
-- the adjoint equations yield a unitary model on graded Hilbert spaces.
#check CatLib.FusionMultiplicity.Rules.Recoupling.categoryTable_numbering
#check CatLib.FusionMultiplicity.Hilbert.ofWeightedRecoupling

/-! ## Simultaneous equations with prescribed phases and dimensions

Fix any finite set of labels with finite multiplicity slots. The joint
ideal records the F- and R-matrices, their inverses and all coherence
conditions. Its points over a field give simultaneous solutions.
-/

#check CatLib.FusionMultiplicity.Rules.symbolIdeal
#check CatLib.FusionMultiplicity.Rules.symbolZeroLocus_extension_iff

-- Assume the duality permutation is involutive and the unit occurs
-- exactly in the distinguished slot of each product (dual a) ⊗ a.
-- The phases are units. The vacuum crossing equation forces the
-- dimensions to be units and also supplies the required rigidity.
#check CatLib.FusionMultiplicity.Rules.BraidingSymbols.HasMonodromy
#check CatLib.FusionMultiplicity.Rules.RigidForm.HasDimensions
#check CatLib.FusionMultiplicity.Rules.BraidingSymbols.vacuum_units
#check CatLib.FusionMultiplicity.Rules.modularIdeal
#check CatLib.FusionMultiplicity.Rules.modularZeroLocus_nonempty_iff

-- Properness detects solutions over any chosen algebraically closed
-- extension. One finite intermediate extension suffices for all symbols.
-- These statements concern the matrices. The categorical realization
-- criterion for modular data is recorded in results.ModularData.
#check CatLib.FusionMultiplicity.Rules.map_modularIdeal
#check CatLib.FusionMultiplicity.Rules.modularIdeal_ne_top_iff_extension
#check CatLib.FusionMultiplicity.Rules.modularIdeal_ne_top_iff_finite
