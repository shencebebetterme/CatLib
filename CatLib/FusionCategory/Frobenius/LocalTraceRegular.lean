/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:27:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTraceOrbit

/-! # Restricting an ordinary fusion category

In the regular module category, the two scalars of the restricted
adjunctions recover the ordinary squared norm of X, even when X itself
is outside E. This is the trace step of Burciu–Palcoux v2, (1.2).
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory FusionCenter BlockMorita
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {E : ObjectProperty C} [ObjectProperty.TensorLE E E E] [E.IsStableUnderRetracts]
    {X : C}

theorem regularTrace {P Q : ObjectProperty C} {Y : C}
    (h : ∀ W, P W → Q (W ⊗ X)) (k : ∀ W, Q W → P (W ⊗ Y))
    (a : ExactPairing X Y) (b : ExactPairing Y X) :
    (adj h k a).unit ≫ (adj k h b).counit = pairingTrace ℂ a b • 𝟙 (𝟭 P.FullSubcategory) := by
  apply NatTrans.ext
  funext W
  apply P.hom_ext
  refine (loop a b W.obj).trans ?_
  rw [rightUnitAction, pairingTrace_asHom ℂ a b, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  rfl

/-- In the regular case E only needs to contain XX*. -/
theorem trace_regular (h : E (X ⊗ (Xᘁ : C))) (s : X ≅ (doubleDual C).obj X) :
    ∃ (d : tensor (forward E X) ⊣ tensor (back h))
      (e : tensor (back h) ⊣ tensor (forward E X)) (l r : ℂ),
      d.unit ≫ e.counit = l • 𝟙 (𝟭 E.FullSubcategory) ∧
      e.unit ≫ d.counit = r • 𝟙 (𝟭 (orbit E X).FullSubcategory) ∧
      l * r = squaredNormOfIso ℂ s :=
  ⟨_, _, _, _, regularTrace (forward E X) (back h) (HasRightDual.exact (X := X)) (reversePairing s),
    regularTrace (back h) (forward E X) (reversePairing s) (HasRightDual.exact (X := X)),
    pairingNorm_reverse ℂ s⟩

end CatLib.Frobenius.LocalTrace
