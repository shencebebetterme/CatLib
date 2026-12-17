/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.EightIdentification
public import CatLib.FusionCategory.Dimension.ReverseTensor

/-! # The eight-object table on the underlying dual

The reverse of the eight-object table is isomorphic to the original via
the swap of labels 3 and 4. Tensor reversal does not change dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {D : Type*} [Category* D] [FusionCategory ℂ D]
local instance reverseFusion : FusionCategory ℂ Dᴹᵒᵖ :=
  FusionCategory.reverseTensor (C := D) (k := ℂ)

private theorem unreverse_mult (X Y Z : Dᴹᵒᵖ) :
    fusionMultiplicity ℂ X.unmop Y.unmop Z.unmop = fusionMultiplicity ℂ Y X Z := by
  let F := unmopFunctor D
  let L := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := Z) (Y := Y ⊗ X))
    ((unmopEquiv D).fullyFaithfulFunctor.map_bijective _ _)
  exact L.finrank_eq.symm

/-- On the unreversed tensor category the same eight-object table occurs. -/
theorem eight_unreverse (h : HeckeCenter Dᴹᵒᵖ) (hm : h.m = candidate 2 0) :
    ∃ e : Fin 8 ≃ SimpleClass D, e 0 = fusionUnitClass ℂ ∧ Row.r8.Realizes e ∧
      categoryTable ℂ e = Eight.based := by
  obtain ⟨e,unit,dims,tab,_⟩ := h.eight_based hm
  let p := Equiv.swap (3 : Fin 8) 4
  let E := unmopEquiv D
  let f := (p.trans e).trans (SimpleClass.equivOfEquivalence E)
  let a (i : Fin 8) : (f i).rep ≅ (e (p i)).rep.unmop := SimpleClass.mapRepIso E.functor (e (p i))
  refine ⟨f,?_,?_,?_⟩
  · let u : (f 0).rep ≅ (fusionUnitClass (C := D) ℂ).rep :=
      a 0 ≪≫ E.functor.mapIso (eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ)
        ≪≫ (fusionUnitClassRepIso ℂ).symm
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨u⟩
  · intro i
    have inv : ∀ i : Fin 8, Row.r8.a (p i) = Row.r8.a i ∧ Row.r8.b (p i) = Row.r8.b i :=
      by unfold p; decide
    refine (fusionFPDim_iso ℂ (a i)).trans ((fusionFPDim_reverse ℂ (e (p i)).rep).symm.trans
      ((dims (p i)).trans ?_))
    simp only [Row.dim, (inv i).1,(inv i).2]
  · funext i j k
    refine (fusionMultiplicity_congr ℂ (a i) (a j) (a k)).trans
      ((unreverse_mult (e (p i)).rep (e (p j)).rep (e (p k)).rep).trans ?_)
    change categoryTable ℂ e (p j) (p i) (p k) = _
    rw [tab]
    unfold p
    revert i j k
    decide +kernel

end CatLib.MoritaClassification.HeckeCenter
