/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:36:59 +08:00
-/
module

public import CatLib.FusionCategory.Core.FermionAnisotropy
public import CatLib.FusionCategory.Core.Nondegenerate
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification

/-! # Weakly anisotropic weakly group-theoretical braided categories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory subBraided
open FusionCenter PointedBraiding
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Inv" => invertibles k C
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

open DeligneTensorProduct
attribute [local instance] fusionProductCategory productBraiding

/-- The nonpointed alternative in Natale's core theorem. The pointed
factor is weakly anisotropic. The Ising factor is specified intrinsically
by nonpointedness and Frobenius–Perron dimension four. -/
def IsingSplittingOver (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type 1) [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] : Prop :=
  ∃ S : ClosedSimpleClasses k C, IsPointedTensorCategory (C := S.Category) ∧
    WeaklyAnisotropic k S.Category ∧ IsMugerNondegenerate S.Category ∧
    IsMugerNondegenerate S.centralizer.Category ∧ S.centralizer.fpDim = 4 ∧
    ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
    Nonempty (LinearBraidedEquivalence k (FusionProduct k S.Category S.centralizer.Category) C)

abbrev IsingSplitting (C : Type 1) [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] : Prop := IsingSplittingOver ℂ C

theorem WeaklyAnisotropic.ising (w : WeaklyAnisotropic k C)
    (weak : IsWeaklyGroupTheoreticalFusion k C) (np : ¬ IsPointedTensorCategory (C := C)) :
    IsingSplittingOver k C := by
  have ty := w.generalized weak np
  obtain ⟨S,pt,ns,nc,d,p,f,hf,tr,j,pair⟩ :=
    ty.exists_fermion_complement_over k (w.nondegenerate weak np)
  have h : FermionComplement S f := ⟨S.pointed_iff_le_invertibles.mp pt,hf,tr,j,pair⟩
  exact ⟨S,pt,h.weaklyAnisotropic ns (ty.weaklyIntegral k) w,ns,nc,d,p,
    ⟨S.mugerBraidedEquivalence ns⟩⟩

/-- Natale, Theorem 4.2. -/
theorem WeaklyAnisotropic.classification (w : WeaklyAnisotropic k C)
    (weak : IsWeaklyGroupTheoreticalFusion k C) :
    IsPointedTensorCategory (C := C) ∨ IsingSplittingOver k C :=
  or_iff_not_imp_left.mpr (w.ising weak)

end CatLib.ClosedSimpleClasses
