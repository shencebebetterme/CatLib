/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:09:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.Indecomposable
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Morita.DeligneBlock
public import CatLib.TensorCategory.Deligne.FPDimension
public import CatLib.TensorCategory.FPdimCatEquivalence
public import CatLib.TensorCategory.Center.RegularFactorization

/-! # Dimension of the center of a Deligne product

For indecomposable multifusion categories pass to any two simple
summands of the units. Their diagonal blocks are fusion and form the
diagonal of the product. Hence the formula for the product of fusion
categories also gives the dimension of the center in this generality.

See Kong–Zheng, *The center functor is fully faithful*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits BlockMorita TensorCategory FusionCenter
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option synthInstance.maxSize 2048

universe v
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]

/-- The square of the global FP dimension of any diagonal block gives
the global FP dimension of the whole center. -/
theorem FusionCenter.globalFPDim_diagonal {U : C} [Simple U] (u : Retract U (𝟙_ C))
    (hc : IsIndecomposableMultitensorCategory C) :
    letI := blockFusion k u
    fusionGlobalFPDim (C := Center C) k = fusionGlobalFPDim (C := Block u u) k ^ 2 := by
  let := blockFusion k u
  let e := diagonalCenterEquivalence k u hc
  let := fusionCategory_center k (Block u u)
  let := AdmitsFusion.ofExisting k (Center (Block u u))
  have t : IsTensorEquivalent k (Center C) (Center (Block u u)) :=
    ⟨e.equiv.functor, inferInstance, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩
  let := t.symm.isFusion
  exact (FPdimCat_eq_of_isTensorEquivalent k t).trans (globalFPDim_center k)

theorem FusionCenter.globalFPDim_center_reverse (hc : IsIndecomposableMultitensorCategory C)
    (nz : ¬ IsZero (𝟙_ C)) :
    letI := MultifusionCategory.reverseTensor k C
    fusionGlobalFPDim (C := Center Cᴹᵒᵖ) k = fusionGlobalFPDim (C := Center C) k := by
  let := MultifusionCategory.reverseTensor k C
  let := (fusion_center_of_indecomposable k hc ⟨_, nz⟩).1
  let := AdmitsFusion.ofExisting k (Center C)
  let : (CenterOpposite.functor C).Additive := ⟨fun {_ _ _ _} => Center.ext _ _ rfl⟩
  have t : IsTensorEquivalent k (Center C) (Center Cᴹᵒᵖ) :=
    ⟨CenterOpposite.functor C, inferInstance, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩
  let := t.isFusion
  exact (FPdimCat_eq_of_isTensorEquivalent k t).symm

/-- Multiplicativity of the global FP dimension of the Drinfeld center
for indecomposable multifusion factors. -/
theorem TensorCategory.IsDeligneProduct.globalFPDim_center_mul
    {J : C × D ⥤ E} [J.Monoidal] (h : IsDeligneProduct k J)
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D)) :
    fusionGlobalFPDim (C := Center E) k =
      fusionGlobalFPDim (C := Center C) k * fusionGlobalFPDim (C := Center D) k := by
  obtain ⟨U, _, ⟨u⟩⟩ := exists_simple_unit_retract k nc
  obtain ⟨V, _, ⟨v⟩⟩ := exists_simple_unit_retract k nd
  let := AdmitsMultifusion.ofExisting k C
  let := AdmitsMultifusion.ofExisting k D
  let p := pairUnit J u v
  let : Simple (J.obj (U,V)) := h.simple_obj inferInstance inferInstance
  let := blockFusion k u
  let := blockFusion k v
  let := blockFusion k p
  let := AdmitsFusion.ofExisting k (Block u u)
  let := AdmitsFusion.ofExisting k (Block v v)
  let := AdmitsFusion.ofExisting k (Block p p)
  let : (blockPair J u v).Monoidal := blockPairMonoidal k J u v
  have b : IsDeligneProduct k (blockPair J u v) := isDeligneProduct_blockPair u v h
  rw [globalFPDim_diagonal k p (h.indecomposable hc hd), globalFPDim_diagonal k u hc,
    globalFPDim_diagonal k v hd, b.FPdimCat_eq_mul, mul_pow]

end CatLib
