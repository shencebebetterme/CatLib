/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:38:40 +08:00
-/
module

public import CatLib.Models.Ising
public import CatLib.Models.Ising.Unitary
public import CatLib.Models.Ising.UnitaryCoefficients
public import CatLib.Models.GradedHilbert.UnitaryModular

/-! # The intrinsic unitary modular Ising category -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib.GradedHilbert
namespace CatLib.Ising
set_option backward.isDefEq.respectTransparency false

/-- The Ising objects with orthonormal bases on their homogeneous components. -/
abbrev HilbertCategory := Recoupled recoupling

/-- The published ribbon twist gives the positive unitary modular structure. -/
@[instance_reducible] instance hilbertUMTC : UMTC HilbertCategory :=
  Recoupled.unitaryModular recoupling ribbon modular RankThree.ising_associator_real
    braiding twist channels_symmetric (fun a b c => (braiding_supported a b c).2) crossing (fun _ => rfl)
    braiding_phase twist_phase (Recoupled.positive_trace_of_lines recoupling ribbon
      dimension dimension_positive trace_line)
    (Recoupled.standardSolutions_of_lines recoupling ribbon RankThree.ising_associator_real dimension
      dimension_positive (fun a => (selfDual a a).trans (by simp)) dimension_mul_F trace_line)

/-- Forget the homogeneous Hilbert bases, retaining the chosen tensor product. -/
def hilbertEquivalence : HilbertCategory ≌ Category := (Recoupled.forget recoupling).asEquivalence

instance : hilbertEquivalence.functor.Monoidal := inferInstanceAs (Recoupled.forget recoupling).Monoidal
instance : hilbertEquivalence.functor.Additive := { map_add := rfl }
instance : hilbertEquivalence.functor.Linear ℂ := { map_smul := fun _ _ => rfl }

/-- The simple objects have the same labels as the underlying graded category. -/
def hilbertLabels : Label ≃ SimpleClass HilbertCategory :=
  Recoupled.numbering recoupling (GradedVec.simpleClassEquiv ℂ)

/-- Forgetting bases sends the intrinsic ribbon twist to the original twist. -/
theorem forget_hilbert_twist (X : HilbertCategory) :
    hilbertEquivalence.functor.map ((RibbonCategory.ribbon (C := HilbertCategory)).θ.hom.app X) =
      ribbon.θ.hom.app (hilbertEquivalence.functor.obj X) := rfl

/-- In the published labeling the intrinsic ribbon has the original unnormalized S-matrix. -/
theorem hilbert_sMatrix :
    ((RibbonCategory.ribbon (C := HilbertCategory)).sMatrix ℂ).submatrix hilbertLabels hilbertLabels = S := by
  let : (Recoupled.forget recoupling).Additive := { map_add := rfl }
  let : (Recoupled.forget recoupling).Linear ℂ := { map_smul := fun _ _ => rfl }
  exact (Recoupled.sMatrix_numbered recoupling ribbon (GradedVec.simpleClassEquiv ℂ)).trans sMatrix_eq

end CatLib.Ising
