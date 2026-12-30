/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:42:03 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InducedParts
public import CatLib.FusionCategory.Grading.EtaleDegrees

/-! # Free modules and carriers under quotient degree decomposition

The projection in the category of right modules is computed on
carriers by summing the ambient projections in the corresponding
coset. The free functor and the forgetful functor both preserve the
resulting splittings.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 5000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)
    [normal : (ha.degreeSupport γ).Normal] [fin : Fintype (ha.degreeSupport γ)] (g : G)
local notation "F" => Monad.free (rightModuleMonad A)
local notation "D" => RightModules A
local notation "T" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k (F))
local notation "p" => RightModules.free_dominant (And.right (And.left ha))
local notation "K" => degreeSupport ha γ
local notation "π" => QuotientGroup.mk' (K)

local notation "d" => moduleGrading ha γ
local notation "c" => FusionGrading.cosetDegrees (K) g
local notation "h" => FusionGrading.cosetDegrees_cover γ (K) g

omit fin in
/-- The free module of a homogeneous simple belongs to its quotient degree. -/
theorem free_graded (i : SimpleClass C) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (d).component k (D) ((π) (γ.degree i)) ((F).obj i.rep) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  let : (γ.degreeKernel (T)).Normal := normal
  exact γ.graded_induced (F) (p) i

/-- A module projection, evaluated on its underlying object. -/
theorem module_degreeProjector (M : D) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (((d).degreeProjector ((π) g)).app M).f =
      ∑ x : K, (γ.degreeProjector (g * x.val)).app M.A := by
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  exact γ.degreeProjector_adjoint (π) _ (c) (h) (d) (F) (ha.free_graded γ)
    (rightModuleMonad A).adj M

/-- The carrier of the homogeneous module part is the biproduct of
the homogeneous parts of its carrier over a coset. -/
def carrierPartIso (M : D) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    ((d).homogeneousPart ((π) g) M).obj.A ≅
      ⨁ fun x : K => (γ.homogeneousPart (g * x.val) M.A).obj := by
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  exact (γ.adjointFiberPartIso (π) _ (c) (h) (d) (F) (ha.free_graded γ)
    (rightModuleMonad A).adj).app M

/-- The free module on the biproduct over the coset is the homogeneous
part of the free module in the quotient. -/
def freePartIso (X : C) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (F).obj (⨁ fun x : K => (γ.homogeneousPart (g * x.val) X).obj) ≅
      ((d).homogeneousPart ((π) g) ((F).obj X)).obj := by
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  exact (γ.fiberPartIso (π) _ (c) (h) (d) (F) (ha.free_graded γ)).app X

/-- The decomposition respects the inclusion into the carrier. -/
theorem carrierPartIso_hom_ι (M : D) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (ha.carrierPartIso γ g M).hom ≫
      biproduct.desc (fun x : K => (γ.homogeneousPart (g * x.val) M.A).ι) =
      ((d).homogeneousPart ((π) g) M).ι.f := by
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  exact γ.adjointFiberPartIso_hom_ι (π) _ (c) (h) (d) (F) (ha.free_graded γ)
    (rightModuleMonad A).adj M

/-- The free module comparison respects the inclusions of all fine parts. -/
theorem freePartIso_hom_ι (X : C) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    (ha.freePartIso γ g X).hom ≫ ((d).homogeneousPart ((π) g) ((F).obj X)).ι =
      (F).map (biproduct.desc fun x : K => (γ.homogeneousPart (g * x.val) X).ι) := by
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  exact γ.fiberPartIso_hom_ι (π) _ (c) (h) (d) (F) (ha.free_graded γ) X

theorem fpDim_graded_free (X : C) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (D)
    fusionFPDim k ((d).homogeneousPart ((π) g) ((F).obj X)).obj =
      ∑ x : K, fusionFPDim k (γ.homogeneousPart (g * x.val) X).obj := by
  let := ha.1.1
  let := RightModules.fusion k A ha
  let := SimpleClass.fintype k (D)
  exact γ.homogeneousPart_fpDim_image (π) _ (c) (h) (d) (F) (ha.free_graded γ) X

end CatLib.IsConnectedEtaleAlgebraObject
