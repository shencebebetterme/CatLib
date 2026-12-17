/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:06:56 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Frobenius–Perron dimensions of Deligne products

In a fusion model of the Deligne product the exterior functor is strong monoidal
for componentwise tensor on pairs. Its two slices at the tensor units preserve
FP dimension. The classification of simple objects gives the global formula.
See EGNO, *Tensor Categories*, §§4.5–4.6 and 6.1.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Functor MonoidalCategory
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C D P : Type*} [Category* C] [Category* D]
  [Category* P] [FusionCategory k C] [FusionCategory k D] [FusionCategory k P]

/-- A separately right-exact bilinear strong monoidal functor multiplies the
FP dimensions of its arguments. This also applies to tensor multiplication
of commuting fusion subcategories. -/
theorem RightExactBilinearFunctor.fpDim_obj (H : RightExactBilinearFunctor k C D P)
    [H.obj.Monoidal] (X : C) (Y : D) :
    fusionFPDim k (H.obj.obj (X, Y)) = fusionFPDim k X * fusionFPDim k Y := by
  let L := Prod.sectL C (𝟙_ D) ⋙ H.obj
  let R := Prod.sectR (𝟙_ C) D ⋙ H.obj
  let : L.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (H.property.1 _).1
  let : R.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (H.property.2 _).1
  let e := (Functor.Monoidal.εIso H.obj).symm
  have l := fusionFPDim_map k L (fun A B =>
    H.obj.mapIso ((Iso.refl (A ⊗ B)).prod (λ_ (𝟙_ D)).symm) ≪≫
      (Functor.Monoidal.μIso H.obj (A, 𝟙_ D) (B, 𝟙_ D)).symm) e X
  have r := fusionFPDim_map k R (fun A B =>
    H.obj.mapIso ((λ_ (𝟙_ C)).symm.prod (Iso.refl (A ⊗ B))) ≪≫
      (Functor.Monoidal.μIso H.obj (𝟙_ C, A) (𝟙_ C, B)).symm) e Y
  let factor : H.obj.obj (X, Y) ≅ L.obj X ⊗ R.obj Y :=
    H.obj.mapIso ((ρ_ X).symm.prod (λ_ Y).symm) ≪≫
      (Functor.Monoidal.μIso H.obj (X, 𝟙_ D) (𝟙_ C, Y)).symm
  rw [fusionFPDim_iso k factor, fusionFPDim_tensor, l, r]

namespace DeligneTensorProduct
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] {E F Q : Type (u+1)}
  [Category.{u} E] [Category.{u} F] [Category.{u} Q]
  [FusionCategory K E] [FusionCategory K F] [FusionCategory K Q]

/-- The global FP dimension of a fusion Deligne product is the product of the
global FP dimensions of its factors. -/
theorem globalFPDim (T : DeligneTensorProduct.{u,u+1} K E F Q) [T.tensor.obj.Monoidal] :
    fusionGlobalFPDim (C := Q) K = fusionGlobalFPDim (C := E) K * fusionGlobalFPDim (C := F) K := by
  classical
  let c := labelEquiv K E
  let d := labelEquiv K F
  let sc := split_of_isAlgClosed E K
  let sd := split_of_isAlgClosed F K
  have hc := IsMultifusionCategory.semisimple (C := E) (k := K)
  have hd := IsMultifusionCategory.semisimple (C := F) (k := K)
  let e := simpleEquiv c d sc sd hc hd T
  let := Fintype.ofFinite (simpleLabels.{u} E)
  let := Fintype.ofFinite (simpleLabels.{u} F)
  have dim (p : simpleLabels.{u} E × simpleLabels.{u} F) :
      fusionFPDim K (e p).rep = fusionFPDim K (c p.1).rep * fusionFPDim K (d p.2).rep :=
    (fusionFPDim_iso K (simpleEquivRepIso c d sc sd hc hd T p)).trans
      (RightExactBilinearFunctor.fpDim_obj K T.tensor _ _)
  rw [fusionGlobalFPDim_numbering K e, fusionGlobalFPDim_numbering K c, fusionGlobalFPDim_numbering K d]
  simp only [dim, mul_pow, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end DeligneTensorProduct
end CatLib
