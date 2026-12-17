/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:36:59 +08:00
-/
module

public import CatLib.FusionCategory.Center.Morita
public import CatLib.FusionCategory.Center.EquivalentDimensions
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.FusionCategory.Dimension.ReverseTensor
public import CatLib.FusionCategory.SemisimpleDual

/-! # Recognizing a Morita witness from a dominant comparison

For a nonzero indecomposable finite semisimple module category `M`, the central
action compares the centers of `C` and its dual, giving `FPdim(C*_M) = FPdim(C)`.
Thus a dominant tensor functor `B^rev → C*_M` yields an actual Morita equivalence
whenever the centers of `B` and `C` are tensor equivalent. This is the dimension
step in EGNO, *Tensor Categories*, Theorem 8.12.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [Nonempty (SimpleClass M)]
  (ss : ∀ m : M, IsFiniteSemisimple m) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
local notation "D" => DualModuleCategory C M k

include ss irr

/-- For every nonzero indecomposable finite semisimple `C`-module category,
`FPdim(Fun_C(M,M)) = FPdim(C)` for the composition tensor. -/
theorem DualModuleCategory.globalFPDim :
    letI := DualModuleCategory.fusion (C := C) k ss irr
    letI := (DualModuleCategory.fusion (C := C) k ss irr).rigid
    fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k := by
  let := DualModuleCategory.fusion (C := C) k ss irr
  let := (DualModuleCategory.fusion (C := C) k ss irr).rigid
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let s : SimpleClass M := Classical.choice inferInstance
  let : (doubleDualAction k C M).IsEquivalence := doubleDualIsEquivalence k ss s.rep (Simple.not_isZero _)
  let E := centerEquivalence k C M
  let := reverseBraiding (Center D)
  exact (FusionCenter.globalFPDim_of_center_equivalence k E.equiv).symm

variable {B : Type*} [Category* B] [FusionCategory k B]

/-- A dominant right action `B^rev → Fun_C(M,M)` exhibits `M` as a Morita
witness if `FPdim(B) = FPdim(C)`. -/
theorem morita_of_dominant_dualFunctor (F : Bᴹᵒᵖ ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
    (dom : IsDominant F) (dim : fusionGlobalFPDim (C := B) k = fusionGlobalFPDim (C := C) k) :
    AreCategoricallyMoritaEquivalent.{w,v} k C B := by
  let := FusionCategory.reverseTensor (C := B) (k := k)
  let := DualModuleCategory.fusion k ss irr
  let := (DualModuleCategory.fusion (C := C) k ss irr).rigid
  have eq : fusionGlobalFPDim (C := Bᴹᵒᵖ) k = fusionGlobalFPDim (C := D) k :=
    (fusionGlobalFPDim_reverse (C := B) k).trans (dim.trans (DualModuleCategory.globalFPDim k ss irr).symm)
  let := (isEquivalence_iff_globalFPDim_of_dominant k F dom).mpr eq
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun P _ m => projective_of_semisimple ss _, ⟨{ equiv := F.asEquivalence, linear := ?_ }⟩⟩
  intro X Y r f g m
  change (F.map (r • f.mop + g.mop)).unmop.hom.hom.app m = _
  rw [F.map_add, F.map_smul]
  rfl

/-- A tensor equivalence of centers ensures the dimension hypothesis for a
dominant comparison `B^rev → Fun_C(M,M)`. -/
theorem morita_of_centerEquivalence_of_dominant
    (E : Center B ≌ Center C) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear k]
    (F : Bᴹᵒᵖ ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] (dom : IsDominant F) :
    AreCategoricallyMoritaEquivalent.{w,v} k C B :=
  morita_of_dominant_dualFunctor k ss irr F dom (FusionCenter.globalFPDim_of_center_equivalence k E)

end CatLib
