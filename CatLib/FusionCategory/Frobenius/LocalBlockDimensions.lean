/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:39:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockDivisibility
public import CatLib.FusionCategory.Frobenius.LocalBlockOpposite
public import CatLib.FusionCategory.Frobenius.LocalRectangular

/-! # Dual blocks have the same normalized dimensions

Equation (9.2) and the resulting equality of the two global FP dimensions.
The hypothesis that the rectangular block is nonzero is witnessed by a
simple object of that block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096


open BlockMorita LocalBlock
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion LocalBlock.action diagonalPreadditive
variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))

theorem end_symmetry (J : Block u v) :
    fusionFPDim ℂ (homObj J J) = fusionFPDim ℂ (homObj (opposite J) (opposite J)) := by
  refine (rectangular_fpDim J (opposite J)).trans (fusionFPDim_iso ℂ ?_)
  exact (block v v).isoMk (whiskerLeftIso _ (((block u v).ι.mapIso (oppositeOpposite J)).symm))

section
variable [Fintype (SimpleClass (Block u v))] [Nonempty (SimpleClass (Block u v))]
    [Fintype (SimpleClass (Block v u))] [Nonempty (SimpleClass (Block v u))]
    {d : Block u v → ℝ} (hd : IsModuleFPDimension (C := Block u u) ℂ d)
    (n : mass d = fusionGlobalFPDim (C := Block u u) ℂ)
    {d' : Block v u → ℝ} (hd' : IsModuleFPDimension (C := Block v v) ℂ d')
    (n' : mass d' = fusionGlobalFPDim (C := Block v v) ℂ)

include hd hd' n n' in
theorem equation9_2 (J : Block u v) :
    d J ^ 2 = fusionFPDim ℂ (homObj J J) ∧
    fusionFPDim ℂ (homObj J J) = fusionFPDim ℂ (homObj (opposite J) (opposite J)) ∧
    fusionFPDim ℂ (homObj (opposite J) (opposite J)) = d' (opposite J) ^ 2 :=
  ⟨(block_fpDim u v hd n J).symm,end_symmetry u v J,block_fpDim v u hd' n' _⟩

include hd hd' n n' in
theorem opposite_dim (J : Block u v) : d J = d' (opposite J) := by
  obtain ⟨e,f,g⟩ := equation9_2 u v hd n hd' n' J
  have a := hd.nonneg (LocalBlock.semisimple u v J)
  have b := hd'.nonneg (LocalBlock.semisimple v u (opposite J))
  exact (sq_eq_sq₀ a b).mp (e.trans (f.trans g))

end

theorem diagonal_fpDim (J : Block u v) [Simple J] :
    fusionGlobalFPDim (C := Block u u) ℂ = fusionGlobalFPDim (C := Block v v) ℂ := by
  let := LocalBlock.finite u v
  let := LocalBlock.finite v u
  let := LocalBlock.linear u v
  let := LocalBlock.linear v u
  let := SimpleClass.fintype ℂ (Block u v)
  let := SimpleClass.fintype ℂ (Block v u)
  let : Nonempty (SimpleClass (Block u v)) := ⟨SimpleClass.of J⟩
  let : Nonempty (SimpleClass (Block v u)) := ⟨oppositeEquiv u v (SimpleClass.of J)⟩
  obtain ⟨d,⟨hd,n⟩,_⟩ := existsUnique_moduleFPDimension ℂ (block_ind u v) (LocalBlock.semisimple u v)
  obtain ⟨t,⟨ht,m⟩,_⟩ := existsUnique_moduleFPDimension ℂ (block_ind v u) (LocalBlock.semisimple v u)
  rw [← n,← m]
  apply Fintype.sum_equiv (oppositeEquiv u v)
  intro i
  rw [opposite_dim u v hd n ht m,ht.iso (oppositeEquiv_rep u v i) (LocalBlock.semisimple v u _)]

end CatLib.Frobenius.Local
