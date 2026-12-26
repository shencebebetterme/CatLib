/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:57:27 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.ReverseTensor

/-! # FP dimensions under tensor reversal

Tensor reversal preserves the object dimensions and their global sum of
squares. Reversing the multiplication order has no effect on the positive
real-valued dimension character.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Classical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The reverse tensor category has `FPdim(X^rev) = FPdim(X)`. -/
theorem fusionFPDim_reverse (X : Cᴹᵒᵖ) :
    letI := FusionCategory.reverseTensor (C := C) (k := k)
    fusionFPDim k X = fusionFPDim k X.unmop := by
  let := FusionCategory.reverseTensor (C := C) (k := k)
  let F := unmopFunctor C
  let : F.Additive := inferInstanceAs (unmopFunctor C).Additive
  let (Y : Cᴹᵒᵖ) : CategoryTheory.Projective Y :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Y
  obtain ⟨_, _⟩ := exact_of_all_projective F
  let χ := fusionFPCharacter (C := C) k
  let ρ := GrothendieckRing.lift (fun Y : Cᴹᵒᵖ => χ (GrothendieckRing.of (F.obj Y)))
    (fun e => congrArg χ (GrothendieckRing.of_iso (F.mapIso e)))
    (fun S h => (congrArg χ (GrothendieckRing.of_shortExact (S.map F) (h.map_of_exact F))).trans (map_add ..))
    (fun Y Z => by
      change χ (GrothendieckRing.of (Z.unmop ⊗ Y.unmop)) = _
      rw [GrothendieckRing.of_tensor, map_mul, mul_comm]
      rfl)
    (by change χ (GrothendieckRing.of (𝟙_ C)) = _; rw [GrothendieckRing.of_unit, map_one])
  have val (Y : Cᴹᵒᵖ) : ρ (GrothendieckRing.of Y) = fusionFPDim k Y.unmop :=
    (GrothendieckRing.lift_of ..).trans (fusionFPCharacter_of k _)
  exact (fusionFPDim_unique k ρ (fun i => (val i.rep) ▸ (TensorCategory.FrobeniusPerron.FPdim_nonneg _)) X).symm.trans (val X)

/-- The same simple representatives give `FPdim(C^rev) = FPdim(C)`. -/
theorem fusionGlobalFPDim_reverse :
    letI := FusionCategory.reverseTensor (C := C) (k := k)
    fusionGlobalFPDim (C := Cᴹᵒᵖ) k = fusionGlobalFPDim (C := C) k := by
  let := FusionCategory.reverseTensor (C := C) (k := k)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Cᴹᵒᵖ)
  let := Fintype.ofFinite (SimpleClass Cᴹᵒᵖ)
  let e := unmopEquiv C
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass Cᴹᵒᵖ)),
    fusionGlobalFPDim_numbering k (SimpleClass.equivOfEquivalence e)]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (· ^ 2) ((fusionFPDim_reverse k i.rep).trans
    (fusionFPDim_iso k (SimpleClass.mapRepIso e.functor i)).symm)

end CatLib
