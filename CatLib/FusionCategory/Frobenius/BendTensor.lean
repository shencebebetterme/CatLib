/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:08:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BendComposition

/-! # Tensor products of bent inputs

The identification of the reversed dual factors with the dual of
the product is itself built from cups, caps and coherence maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
variable {p : PivotalStructure C} {R : ExtraArrows C} {w : AbsoluteValue k ℝ≥0}
    (A B D E : Shape C)

namespace Expansion

theorem pairCap :
    Expansion p R w (.prod (.prod B.dual A.dual) (.prod A B)) .one
      (ε_ (A.eval ⊗ B.eval) (((B.eval)ᘁ : C) ⊗ ((A.eval)ᘁ : C))) := by
  let u : Expansion p R w (.prod (.prod B.dual A.dual) (.prod A B)) .one _ :=
    (move (.assoc B.dual A.dual (A.prod B))).comp
      ((left B.dual (move (.symm (.assoc A.dual A B)))).comp
        ((left B.dual ((pure (.cap A)).right B)).comp
          ((left B.dual (move (.left B))).comp (pure (.cap B)))))
  rw [ExactPairing.tensor_evaluation]
  convert u using 1
  dsimp only [Shape.eval,Iso.symm_hom]
  monoidal

theorem dualTensor :
    Expansion p R w (.prod B.dual A.dual) (A.prod B).dual
      (rightDualTensorIso A.eval B.eval).inv := by
  let D := B.dual.prod A.dual
  let X := A.prod B
  exact (move (.symm (.right D))).comp ((left D (pure (.cup X))).comp
    ((left D ((id X).right X.dual)).comp ((move (.symm (.assoc D X X.dual))).comp
      (((pairCap A B).right X.dual).comp (move (.left X.dual))))))

end Expansion

theorem tensorHom_model :
    ∃ F, Expansion p R w (.prod (A.hom B) (D.hom E))
        ((A.prod D).hom (B.prod E)) F ∧
      ∀ (f : A.eval ⟶ B.eval) (g : D.eval ⟶ E.eval),
        joinCols (bent f) (bent g) ≫ F = bent (f ⊗ₘ g) := by
  open Expansion in
    refine ⟨_,(move (.assoc B A.dual (D.hom E))).comp
      ((left B (move (.braid A.dual (D.hom E)))).comp
        ((left B (move (.assoc E D.dual A.dual))).comp
          ((move (.symm (.assoc B E (D.dual.prod A.dual)))).comp
            (left (B.prod E) (dualTensor A D))))),?_⟩
  intro f g
  simpa only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
    Category.comp_id] using! (bent_tensor f g (Center.ofBraidedObj ((A.eval)ᘁ : C)).2
      =≫ (B.eval ⊗ E.eval) ◁ (rightDualTensorIso A.eval D.eval).inv)

end CatLib.Frobenius.Contraction
