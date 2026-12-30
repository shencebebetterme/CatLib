/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:50:18 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Category
public import CatLib.Models.NearGroupFour.Dimension
public import CatLib.Models.NearGroupFour.Evaluation
public import CatLib.Models.NearGroupFour.Faces
public import CatLib.Models.NearGroupFour.Orthogonality
public import CatLib.Models.NearGroupFour.Representatives

/-! # Unitary categorifications of both order-four near-group rules

Both rank-five rows attaining multiplicity four are realized. The two
categories have identical simple dimensions and inequivalent tensor
structures. The same numbered table describes the original algebraic
model and its unitary presentation on graded Hilbert spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open Coeff

set_option backward.isDefEq.respectTransparency false

variable (s : Shape)

/-- The five associativity maps agree entrywise on all paths. -/
theorem pentagon : ((arithmetic s).symbols s).Pentagon :=
  Translation.pentagon s (arithmetic s) (rotate s)
    (Translation.first s) (Translation.second s) (Translation.third s)
    (Translation.last s) (Translation.mixed s) (Translation.representatives s)

theorem certificate : Certificate s (arithmetic s) value 4 where
  evaluation := evaluation s
  rows := rows s
  columns := columns s
  pentagon := pentagon s
  triangle := triangle s
  vacuum := vacuum s
  invDim_ne := invDim_ne s
  star_value := star_value s
  star_den := by norm_num

/-- A categorification on graded vector spaces. -/
def realization : FusionTable.Realization.{1,0} ℂ (RankFive.table_laws (row s)) :=
  (certificate s).realization

/-- The unitary presentation, including the linear tensor equivalence. -/
def unitaryModel : GradedHilbert.UnitaryModel (realization s).C :=
  (certificate s).unitaryModel

/-- The same based-ring identification transported to graded Hilbert spaces. -/
def unitaryRealization : FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws (row s)) :=
  (certificate s).unitaryRealization

theorem unitary_indices :
    (unitaryRealization s).identification.indices = (realization s).identification.indices.trans
      (SimpleClass.equivOfEquivalence (unitaryModel s).tensorEquivalence.symm) := rfl

theorem unitary_table : categoryTable ℂ (unitaryRealization s).identification.indices =
    RankFive.table (row s) :=
  (RankFive.table_laws (row s)).marking_table (unitaryRealization s).identification

theorem inequivalent : ¬ TensorCategory.IsTensorEquivalent ℂ
    (unitaryRealization .klein).C (unitaryRealization .cyclic).C := by
  intro h
  cases shape_of_equivalent (unitaryRealization .klein).toRealization
    (unitaryRealization .cyclic).toRealization h

/-- A unitary model for every entry attaining the sharp multiplicity
bound in the published rank-five registry. -/
theorem maximal_multiplicity (m : RankFive.Model) (hm : (RankFive.table m).multiplicity = 4) :
    ∃ P : FusionTable.Realization.{1,0} ℂ (RankFive.table_laws m),
      Nonempty (GradedHilbert.UnitaryModel P.C) := by
  rcases (RankFive.sharp_multiplicity m).2.mp hm with rfl|rfl
  · exact ⟨realization .cyclic, ⟨unitaryModel .cyclic⟩⟩
  · exact ⟨realization .klein, ⟨unitaryModel .klein⟩⟩

end CatLib.NearGroupFour
