/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:13:30 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.IdentityAutomorphisms
public import CatLib.FusionCategory.Grading.UniversalIndex
public import CatLib.FusionCategory.Grading.FaithfulSimple
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Universal degrees and the center of a finite group -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Category Limits
open scoped Classical FiniteGroupRepresentations
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "U" => fusionUniversalGradingGroup k C
local notation "V" => semisimpleUniversalGradingGroup k C

/-- The two presentations of the universal group impose the same relations. -/
def gradingComparison : U ≃* V := by
  let d : SemisimpleGrading k C U := {
    degree := (fusionUniversalGrading k C).degree
    mul_degree i j l h := (fusionUniversalGrading k C).mul_degree i j l
      ((fusion_coeff_ne_zero_iff k i j l).mpr
        ((GrothendieckRing.composition_coeff_ne_zero_iff k (IsMultifusionCategory.semisimple k)
          i j l).mp h)) }
  let f := compositionGrading k C
  refine { (f.lift _) with
    invFun := d.lift _
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C x
    exact (congrArg (d.lift _) (f.lift_degree _ i)).trans (d.lift_degree _ i)
  · intro x
    obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k) x
    exact (congrArg (f.lift _) (d.lift_degree _ i)).trans (f.lift_degree _ i)

variable [CharZero k]

/-- For braided fusion categories, finite abelian self-duality identifies
the universal group with the group of tensor automorphisms of the identity.
The choice of self-duality is not canonical. -/
theorem universal_aut [BraidedCategory C] : Nonempty (U ≃* TensorIdentityAut C) := by
  have c : IsMulCommutative V := (fusionBasedRingData (C := C) k).faithfulGrading_isMulCommutative
    (fusionBasedRingData_isFusion k).2 (compositionGrading k C)
    (semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k))
    (fusionClassBasis_comm k)
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := isMulCommutative_iff.mp c }
  let := fusionUniversalGradingGroup_finite k C
  let : Finite V := Finite.of_equiv U (gradingComparison k C).toEquiv
  obtain ⟨d⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity V k
  exact ⟨(gradingComparison k C).trans (d.symm.trans
    (TensorIdentityAut.characterEquiv k (IsMultifusionCategory.semisimple k)).symm)⟩

variable {C} (G : Type u) [Group G] [Finite G]

theorem universal_of_equivalence (e : C ≌ FDRep k G) [e.functor.Monoidal] :
    Nonempty (U ≃* Subgroup.center G) := by
  let := BraidedCategory.ofFullyFaithful e.functor
  obtain ⟨i⟩ := universal_aut k C
  exact ⟨i.trans ((TensorIdentityAut.transportEquiv e).trans (centerEquivAut k G).symm)⟩

/-- Gelaki–Naidu, Lemma 6.2. -/
theorem universal_center [Fintype (SimpleClass (FDRep k G))] :
    Nonempty (fusionUniversalGradingGroup k (FDRep k G) ≃* Subgroup.center G) :=
  universal_of_equivalence k G CategoryTheory.Equivalence.refl

end CatLib.FiniteGroupRepresentations
