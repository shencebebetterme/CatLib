/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:30:10 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RightTranslations
public import CatLib.FusionCategory.Center.DominantMorita
public import CatLib.FusionCategory.Witt.Uniqueness

/-!
# From a two-sided inverse to a Morita equivalence

Let `M ⊠_D N ≃ C` and `N ⊠_C M ≃ D` be inverse pairings. Full faithfulness of
`Dᴹᵒᵖ ⥤ C*_M` bounds `FPdim(D)` by `FPdim(C)`. Reversing the pairings gives
equality, so every module endofunctor lies in the image. Thus the original
right translations give the Morita equivalence, and comparing their centers
gives a linear braided equivalence `Z(C) ≃ Z(D)`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Proposition 4.2 and §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule
universe u
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D C}

namespace InverseBimoduleCategories
variable (p : InverseBimoduleCategories.{u,u+1} k C D M.carrier N.carrier)

/-- Swapping the two pairings exhibits `N` as an inverse bimodule in the other direction. -/
def swap : InverseBimoduleCategories.{u,u+1} k D C N.carrier M.carrier :=
  ⟨p.right, p.left⟩

variable [IsAlgClosed k] [CharZero k]
include p

/-- Right translations embed `Dᴹᵒᵖ` into a fusion category of dimension `FPdim(C)`. -/
theorem globalFPDim_le : fusionGlobalFPDim (C := D) k ≤ fusionGlobalFPDim (C := C) k := by
  let := p.nonempty_simples
  let := FusionCategory.reverseTensor (C := D) (k := k)
  let := DualModuleCategory.fusion k M.semisimple p.indecomposable
  let := (DualModuleCategory.fusion k M.semisimple p.indecomposable).rigid
  have h := FusionImage.globalFPDim_le (k := k) M.rightActionDual p.fullyFaithful_dual
  rwa [fusionGlobalFPDim_reverse, DualModuleCategory.globalFPDim k M.semisimple p.indecomposable] at h

/-- Two-sided invertibility forces `FPdim(C) = FPdim(D)`. -/
theorem globalFPDim_eq : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k :=
  le_antisymm p.swap.globalFPDim_le p.globalFPDim_le

/-- ENO Proposition 4.2, `(i) → (iv)`. The given right action on an invertible
bimodule induces an equivalence `Dᴹᵒᵖ ≃ Fun_C(M,M)`. -/
theorem rightActionDual_isEquivalence : M.rightActionDual.IsEquivalence := by
  let := p.nonempty_simples
  let := FusionCategory.reverseTensor (C := D) (k := k)
  let := DualModuleCategory.fusion k M.semisimple p.indecomposable
  let := (DualModuleCategory.fusion k M.semisimple p.indecomposable).rigid
  apply FusionImage.isEquivalence_of_globalFPDim k M.rightActionDual p.fullyFaithful_dual
  rw [fusionGlobalFPDim_reverse, DualModuleCategory.globalFPDim k M.semisimple p.indecomposable,
    p.globalFPDim_eq]

end InverseBimoduleCategories

namespace FiniteSemisimpleBimoduleCategory
variable [IsAlgClosed k] [CharZero k] (h : M.HasInverse)

/-- The comparison does not use a chosen inverse in its definition.
On objects it is the original right translation `m ↦ m · Y`. -/
theorem HasInverse.rightActionDual_isEquivalence (h : M.HasInverse) :
    M.rightActionDual.IsEquivalence := by
  obtain ⟨N, ⟨p⟩⟩ := h
  exact p.rightActionDual_isEquivalence

/-- The linear tensor equivalence `Dᴹᵒᵖ ≃ Fun_C(M,M)` defined by the original action. -/
def HasInverse.moritaDual (h : M.HasInverse) :
    MoritaDualEquivalence (C := C) (D := D) k M.carrier := by
  let := h.rightActionDual_isEquivalence
  refine { equiv := M.rightActionDual.asEquivalence,
           monoidal := inferInstanceAs M.rightActionDual.Monoidal, linear := ?_ }
  intro X Y r f g m
  change (M.rightActionDual.map (r • f.mop + g.mop)).unmop.hom.hom.app m = _
  rw [Functor.map_add, Functor.map_smul]
  rfl

/-- At `Y : D`, the functor in the comparison is exactly `(− · Y)`. -/
theorem HasInverse.moritaDual_obj (h : M.HasInverse) (Y : D) :
    (h.moritaDual.equiv.functor.obj (mop Y)).unmop.obj.toFunctor =
      MonoidalRightAction.actionRight M.carrier Y := rfl

/-- A two-sided inverse witnesses categorical Morita equivalence over `k`. -/
theorem HasInverse.morita (h : M.HasInverse) : AreCategoricallyMoritaEquivalent.{u+1,u} k C D :=
  ⟨M.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ _ => projective_of_semisimple M.semisimple _, ⟨h.moritaDual⟩⟩

/-- Compare the centers using the two central translation actions on `M` and `D`. -/
def HasInverse.centerEquivalence (h : M.HasInverse) :
    LinearBraidedEquivalence k (Center C) (Center D) :=
  h.moritaDual.braidedCenterEquivalence fun _ _ _ => projective_of_semisimple M.semisimple _

end FiniteSemisimpleBimoduleCategory
end CatLib
