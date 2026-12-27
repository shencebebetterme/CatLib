/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:35:03 +08:00
-/
module

public import CatLib.Models.GradedVec.GroupTable
public import CatLib.Models.GradedVec.Fusion
public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.FusionRing.Grading.DoubleCosetQuotient
public import CatLib.GroupTheory.DoubleCosetS3

/-! # Faithfulness of component products does not detect the adjoint series

For any subgroup of a finite group the homogeneous lines of Vec_G give
a faithful double-coset grading in the sense of Gelaki–Naidu Definition 3.3.
In particular Vec_S₃ is pointed although its double-coset support for the
stabilizer of a point has the Fibonacci rule and never becomes trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory MonoidalCategory DoubleCosetSupport
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Finite G]
    [Fintype (SimpleClass (GradedVec k G))]
local notation "VecG" => GradedVec k G
local notation "B" => fusionBasedRingData (C := VecG) k

/-- The tautological grading of Vec_G by G. -/
def lineGrading : FusionGrading k VecG G where
  degree := (simpleClassEquiv k).symm
  mul_degree i j l nz := by
    let := Fintype.ofFinite G
    let e := (Fintype.equivFin G).symm
    let f := e.trans (simpleClassEquiv k)
    obtain ⟨a,rfl⟩ := f.surjective i
    obtain ⟨b,rfl⟩ := f.surjective j
    obtain ⟨c,rfl⟩ := f.surjective l
    change (fusionClassBasis k).repr (fusionClassBasis k (f a) * fusionClassBasis k (f b)) (f c) ≠ 0 at nz
    rw [fusionClassBasis_mul_coeff, Int.natCast_ne_zero] at nz
    change categoryTable k (e.trans (simpleClassEquiv k)) a b c ≠ 0 at nz
    rw [gradedVec_categoryTable, pointedTable, FusionTable.reindex, FusionTable.ofMul] at nz
    split at nz
    · next eq => simpa only [f, Equiv.trans_apply, Equiv.symm_apply_apply] using eq.symm
    · exact (nz rfl).elim

def doubleCosetGrading (H : Subgroup G) : DoubleCosetGrading (B) H :=
  DoubleCosetGrading.coarsen H (fusionBasedRingData_isFusion k).2 (lineGrading k)

theorem doubleCosetGrading_faithful (H : Subgroup G) : (doubleCosetGrading k H).Faithful :=
  DoubleCosetGrading.coarsen_faithful H (fusionBasedRingData_isFusion k).2
    (lineGrading k) (simpleClassEquiv k).symm.surjective

open DoubleCosetSupport.S3 in
/-- The hypothesis of Definition 3.3 cannot alone imply the lower bound
in Proposition 3.5. Here the grading is faithful, the source is nilpotent,
and the double-coset adjoint series never reaches the unit. -/
theorem point_stabilizer_example :
    letI := SimpleClass.fintype ℂ (GradedVec ℂ S3.G)
    let γ := doubleCosetGrading ℂ H
    γ.Faithful ∧ IsNilpotentFusion (GradedVec ℂ S3.G) ∧
      ¬ (∃ n, ∀ a ∈ series H n, a = DoubleCoset.mk H H 1) ∧ ¬ γ.FullProducts := by
  let := SimpleClass.fintype ℂ (GradedVec ℂ S3.G)
  have nil : IsNilpotentFusion (GradedVec ℂ S3.G) :=
    nilpotent_of_pointed ℂ (pointedFusionStructure ℂ S3.G).pointed
  refine ⟨doubleCosetGrading_faithful ℂ H, nil, mt (nilpotent_iff_subnormal H).mp not_subnormal, ?_⟩
  intro full
  exact not_subnormal (full.subnormal_of_nilpotent ((isNilpotentFusion_iff_basedRing ℂ _).mp nil))

end CatLib.GradedVec
