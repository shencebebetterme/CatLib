/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:52:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.EtaleDegrees
public import CatLib.FusionCategory.Grading.PulledComponents
public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.EssentialImage
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Quotient degrees of local modules

The canonical grading on right modules restricts to local modules.
Its homogeneous parts account exactly for the homogeneous mass of
the underlying object. The local grading need not be faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 5500
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)
    [(ha.degreeSupport γ).Normal]
local notation "D" => RightModules A
local notation "L" => LocalModules A
local notation "I" => ObjectProperty.ι (IsLocalModule A)
local notation "π" => QuotientGroup.mk' (ha.degreeSupport γ)

def localGrading :
    letI := LocalModules.braidedFusion k A ha
    letI := SimpleClass.fintype k (L)
    FusionGrading k (L) (G ⧸ ha.degreeSupport γ) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let := SimpleClass.fintype k (L)
  have h (X : L) (_ : Simple X) : Simple ((I).obj X) :=
    FusionImage.simple k (I) (IsLocalModule A).fullyFaithfulι X
  exact (ha.moduleGrading γ).pullback (I) (SimpleClass.map (I) h)
    (fun i => (SimpleClass.repMapIso (I) h i).symm)

theorem fpDim_local_graded_carrier (g : G) (M : L) :
    letI := LocalModules.braidedFusion k A ha
    letI := SimpleClass.fintype k (L)
    fusionFPDim k (γ.homogeneousPart g M.obj.A).obj =
      fusionFPDim k (γ.homogeneousPart 1 A).obj *
        fusionFPDim k ((ha.localGrading γ).homogeneousPart ((π) g) M).obj := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let := SimpleClass.fintype k (L)
  have h (X : L) (_ : Simple X) : Simple ((I).obj X) :=
    FusionImage.simple k (I) (IsLocalModule A).fullyFaithfulι X
  have q := ha.fpDim_graded_carrier γ g M.obj
  exact q.trans (congrArg (_ * ·) ((ha.moduleGrading γ).homogeneousPart_fpDim_pullback
    (I) (SimpleClass.map (I) h) (fun i => (SimpleClass.repMapIso (I) h i).symm) ((π) g) M))

theorem local_graded_carrier_pos_iff (g : G) (M : L) :
    letI := LocalModules.braidedFusion k A ha
    letI := SimpleClass.fintype k (L)
    0 < fusionFPDim k (γ.homogeneousPart g M.obj.A).obj ↔
      0 < fusionFPDim k ((ha.localGrading γ).homogeneousPart ((π) g) M).obj := by
  let := LocalModules.braidedFusion k A ha
  let := SimpleClass.fintype k (L)
  rw [ha.fpDim_local_graded_carrier γ g M,
    mul_pos_iff_of_pos_left (zero_lt_one.trans_le (ha.one_le_neutral_fpDim γ))]

/-- A simple local module is supported on all the degrees of its coset. -/
theorem localDegree_iff (x : SimpleClass (L)) (g : G) :
    letI := LocalModules.braidedFusion k A ha
    letI := SimpleClass.fintype k (L)
    (ha.localGrading γ).degree x = (π) g ↔
      ∃ i : SimpleClass C, (∃ f : i.rep ⟶ x.rep.obj.A, f ≠ 0) ∧ γ.degree i = g := by
  let := LocalModules.braidedFusion k A ha
  let := SimpleClass.fintype k (L)
  rw [← (ha.localGrading γ).homogeneousPart_rep_pos_iff,← γ.homogeneousPart_fpDim_pos_iff,
    ha.local_graded_carrier_pos_iff γ g x.rep]

end CatLib.IsConnectedEtaleAlgebraObject
