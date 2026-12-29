/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:15:59 +08:00
-/
module

public import CatLib.Models.RepS3.Fusion
public import CatLib.Models.RepS3.Representations
public import CatLib.FusionCategory.FusionChannels.Realization

/-! # The orthogonal model really is Rep(S₃)

Evaluation on the three-plane vacuum tree identifies the original real
orthogonal recoupling with the tensor class of complex representations.
The resulting equivalence matches all three homogeneous lines with the
matrix representations. Exactly one of the three transported braidings
recovers the ordinary symmetry.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3.Orthogonal
open CategoryTheory MonoidalCategory TensorCategory RibbonStructure
open scoped FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

local instance : Fintype G := fintypePerm

def marking : Marking Category :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .repS3) Category _
    category_table).identification

/-- Compute the phase in the original orthonormal basis. -/
@[simp] theorem parameter : marking.parameter = trivial := by
  apply Subtype.ext
  have h := marking.parameter_of_basis recoupling.realization _ recoupling.realization_unital
    recoupling.realization_generates
  rw [h, recoupling.realization_fSymbol]
  change embedding (numerator 2 2 2 0 2 2) / 2 = 1
  rw [show numerator 2 2 2 0 2 2 = 2 by decide]
  norm_num [embedding,Zsqrtd.toReal_apply]

/-- The genuine equivalence between the orthogonal recoupling and the
usual representation category, in character order. -/
theorem rep_equivalence :
    ∃ E : Category ≌ FDRep ℂ G, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (GradedVec.line ℂ (Equiv.swap (1 : Fin 3) 2 i)) ≅ rep i) := by
  obtain ⟨E,l,m,h⟩ := marking.rep_equivalence parameter
  refine ⟨E,l,m,fun i => ⟨?_⟩⟩
  exact E.functor.mapIso (SimpleClass.repOfIso
    (GradedVec.line ℂ (Equiv.swap (1 : Fin 3) 2 i))).symm ≪≫ (h i).some

/-- The three actual braidings on the orthogonal tensor product. -/
def braidings : Phase ≃ BraidedCategory Category := (marking.braidings parameter).symm

theorem braiding_phase (r : Phase) : marking.braidingParameter (braidings r) = r :=
  (marking.braidings parameter).apply_symm_apply r

theorem braided_rep_iff (r : Phase) :
    letI := braidings r
    Nonempty (LinearBraidedEquivalence ℂ Category (FDRep ℂ G)) ↔ r = trivial := by
  let := braidings r
  rw [marking.braided_iff_parameter repMarking, rep_exchange]
  exact congrArg (· = trivial) (braiding_phase r) |>.to_iff

/-- The standard symmetric structure on the orthogonal model. -/
@[instance_reducible] def symmetry : SymmetricCategory Category where
  toBraidedCategory := braidings trivial
  symmetry := by
    let := braidings trivial
    exact marking.symmetric_iff.mpr (braiding_phase trivial)

theorem symmetric_ribbon_rep :
    letI := symmetry
    EquivalentOver ℂ (symmetricRibbon Category) (symmetricRibbon (FDRep ℂ G)) := by
  let := symmetry
  let := BraidedFusionCategory.ofExisting ℂ Category
  rw [marking.ribbon_iff_parameter repMarking,rep_exchange]
  exact braiding_phase trivial

end CatLib.RepS3.Orthogonal
