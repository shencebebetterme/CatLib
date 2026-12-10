module

public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.EssentialImage
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # The rank of a Lagrangian module category

For L Lagrangian in nondegenerate D, central induction identifies the
reverse of D with Z(D_L). The free-module adjunction takes L to I(𝟙),
so dim End_D(L) = rank(D_L). The induced module category is pointed
exactly when this dimension is FPdim(L).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

/-- A fully faithful linear tensor functor between fusion categories of
equal global FP dimension is essentially surjective. -/
theorem FusionImage.isEquivalence_of_globalFPDim (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (eq : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k) : F.IsEquivalence := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  have full : classes k F ff = ⊤ := by
    by_contra ne
    apply (ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne le_top ne)).ne
    rw [fpDim,ClosedSimpleClasses.fpDim_top,eq]
  let : F.EssSurj := ⟨fun Y => (property k F ff Y).mp (by
    rw [full,ClosedSimpleClasses.property_top]; trivial)⟩
  exact ⟨ff.faithful,ff.full,inferInstance⟩

namespace CentralCondensation
variable {D : Type*} [Category* D]

section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] [FusionCategory k D] [BraidedCategory D]
  (A : D) [MonObj A] [IsCommMonObj A] (lag : IsLagrangianAlgebra k A)
  (nd : IsMugerNondegenerate D)

include nd in
/-- For a Lagrangian algebra A, the free central lift D → Z(D_A)
is an equivalence, braided for the reverse braiding on D. -/
theorem lagrangian_induction :
    letI := RightModules.rigid k A lag.1.1.2
    (induction A).IsEquivalence := by
  let := RightModules.rigid k A lag.1.1.2
  let := RightModules.fusion k A lag.1
  let := FusionCategory.center k (RightModules A)
  apply FusionImage.isEquivalence_of_globalFPDim k _ (inductionFullyFaithful k A nd lag.1.2)
  rw [globalFPDim_center,(isLagrangianAlgebra_iff_module_dimension k A lag.1).mp lag,lag.2]
end

variable [FusionCategory ℂ D] [BraidedCategory D] (A : D) [MonObj A] [IsCommMonObj A]
    (lag : IsLagrangianAlgebra ℂ A) (nd : IsMugerNondegenerate D)

include lag nd in
/-- The dimension of End_D(A) counts the simple right A-modules. -/
theorem lagrangian_end_finrank :
    Module.finrank ℂ (A ⟶ A) = Nat.card (SimpleClass (RightModules A)) := by
  let := RightModules.rigid ℂ A lag.1.1.2
  let := RightModules.fusion ℂ A lag.1
  let := FusionCategory.center ℂ (RightModules A)
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := RightModules A)
  let := Fintype.ofFinite (SimpleClass (RightModules A))
  let J := induction A
  let : J.IsEquivalence := lagrangian_induction ℂ A lag nd
  let a := (rightModuleMonad A).adj.ofNatIsoLeft (inductionForgetIso A).symm
  let b := J.asEquivalence.toAdjunction.comp (inductionAdjunction (C := RightModules A) ℂ).2
  let e : A ≅ J.asEquivalence.inverse.obj (centralInductionObj ℂ (𝟙_ (RightModules A))) :=
    (a.rightAdjointUniq b).app (𝟙_ _)
  let t : J.obj A ≅ centralInductionObj ℂ (𝟙_ (RightModules A)) :=
    J.mapIso e ≪≫ J.asEquivalence.counitIso.app _
  let lin := LinearEquiv.ofBijective (J.mapLinearMap ℂ (X := A) (Y := A))
    (J.asEquivalence.fullyFaithfulFunctor.map_bijective A A)
  rw [lin.finrank_eq,(Linear.homCongr ℂ t t).finrank_eq,Nat.card_eq_fintype_card]
  exact inducedUnit_end_finrank

include lag nd in
/-- A Lagrangian with at least FPdim(A) independent endomorphisms has
pointed module category. -/
theorem pointed_of_end_finrank (ge : fusionFPDim ℂ A ≤ (Module.finrank ℂ (A ⟶ A) : ℝ)) :
    letI := RightModules.rigid ℂ A lag.1.1.2
    IsPointedTensorCategory (C := RightModules A) := by
  let := RightModules.rigid ℂ A lag.1.1.2
  let := RightModules.fusion ℂ A lag.1
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := RightModules A)
  let := Fintype.ofFinite (SimpleClass (RightModules A))
  apply (pointed_iff_globalFPDim_eq_rank ℂ).mpr
  refine le_antisymm ?_ (rank_le_globalFPDim ℂ)
  rw [lagrangian_end_finrank A lag nd,Nat.card_eq_fintype_card] at ge
  rwa [(isLagrangianAlgebra_iff_module_dimension ℂ A lag.1).mp lag]

end CentralCondensation
end CatLib
