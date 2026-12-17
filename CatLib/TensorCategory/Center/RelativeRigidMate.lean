/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:53:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Mates of individual crossings

The mate of `b : X ⊗ T ≅ T ⊗ X` gives a map `Y ⊗ T ⟶ T ⊗ Y` when
`Y` is paired with `X`. It is natural in intertwining test maps and
respects the product of test objects. This version of the center
calculation applies to a family of crossings on a monoidal functor's
image, with no assumption of crossings against other objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHalfBraiding
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y T S : C} [ExactPairing X Y]

/-- Slide the test object down to the cap using the inverse crossing. -/
def mateCap (b : X ⊗ T ≅ T ⊗ X) : (Y ⊗ T) ⊗ X ⟶ T :=
  (α_ Y T X).hom ≫ Y ◁ b.inv ≫ (α_ Y X T).inv ≫ ε_ X Y ▷ T ≫ (λ_ T).hom

/-- The mate on the paired strand, before proving invertibility. -/
def mate (b : X ⊗ T ≅ T ⊗ X) : Y ⊗ T ⟶ T ⊗ Y :=
  tensorRightHomEquiv (Y ⊗ T) X Y T (mateCap b)

theorem mate_evaluation (b : X ⊗ T ≅ T ⊗ X) :
    mate (Y := Y) b ▷ X ≫ (α_ T Y X).hom ≫ T ◁ ε_ X Y ≫ (ρ_ T).hom = mateCap b :=
  (tensorRightHomEquiv (Y ⊗ T) X Y T).symm_apply_apply _

/-- Transpose a square relating two crossings. -/
theorem mate_natural {b : X ⊗ T ≅ T ⊗ X} {c : X ⊗ S ≅ S ⊗ X}
    (f : T ⟶ S) (h : X ◁ f ≫ c.hom = b.hom ≫ f ▷ X) :
    Y ◁ f ≫ mate c = mate b ≫ f ▷ Y := by
  have hi : f ▷ X ≫ c.inv = b.inv ≫ X ◁ f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (tensorRightHomEquiv (Y ⊗ T) X Y S).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, mate, Equiv.symm_apply_apply,
    mate, ← tensorRightHomEquiv_naturality, Equiv.symm_apply_apply]
  dsimp [mateCap]
  calc
    _ = 𝟙 _ ⊗≫ Y ◁ (f ▷ X ≫ c.inv) ⊗≫ ε_ X Y ▷ S ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ b.inv ⊗≫ ((Y ⊗ X) ◁ f ≫ ε_ X Y ▷ S) ⊗≫ 𝟙 _ := by
      rw [hi]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Mating commutes with the relative hexagon. -/
theorem mate_crossTests (b : X ⊗ T ≅ T ⊗ X) (c : X ⊗ S ≅ S ⊗ X) :
    mate (Y := Y) (crossTests b c) = (α_ Y T S).inv ≫ mate b ▷ S ≫
      (α_ T Y S).hom ≫ T ◁ mate c ≫ (α_ T S Y).inv := by
  apply (tensorRightHomEquiv (Y ⊗ (T ⊗ S)) X Y (T ⊗ S)).symm.injective
  rw [mate, Equiv.symm_apply_apply]
  symm
  calc
    _ = 𝟙 _ ⊗≫ mate (Y := Y) b ▷ (S ⊗ X) ⊗≫
        T ◁ (mate c ▷ X ≫ (α_ S Y X).hom ≫ S ◁ ε_ X Y ≫ (ρ_ S).hom) ⊗≫ 𝟙 _ := by
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]; monoidal
    _ = 𝟙 _ ⊗≫ (mate b ▷ (S ⊗ X) ≫ (T ⊗ Y) ◁ c.inv) ⊗≫
        T ◁ (ε_ X Y ▷ S) ⊗≫ 𝟙 _ := by rw [mate_evaluation]; dsimp [mateCap]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ⊗ T) ◁ c.inv ⊗≫
        (mate b ▷ X ≫ (α_ T Y X).hom ≫ T ◁ ε_ X Y ≫ (ρ_ T).hom) ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [mate_evaluation]
      simp only [mateCap, crossTests, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      monoidal

/-- The cap intertwines the crossing on Y ⊗ X with the unit crossing. -/
theorem mate_cap_central (b : X ⊗ T ≅ T ⊗ X) :
    ε_ X Y ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv =
      ((α_ Y X T).hom ≫ Y ◁ b.hom ≫ (α_ Y T X).inv ≫
        mate b ▷ X ≫ (α_ T Y X).hom) ≫ T ◁ ε_ X Y := by
  apply (cancel_mono (ρ_ T).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, mate_evaluation]
  dsimp [mateCap]
  simp [← whiskerLeft_comp_assoc]

/-- The cup intertwines the unit crossing with the crossing on X ⊗ Y. -/
theorem mate_cup_central (b : X ⊗ T ≅ T ⊗ X) :
    η_ X Y ▷ T ≫ (α_ X Y T).hom ≫ X ◁ mate b ≫ (α_ X T Y).inv ≫
      b.hom ▷ Y ≫ (α_ T X Y).hom =
    ((λ_ T).hom ≫ (ρ_ T).inv) ≫ T ◁ η_ X Y := by
  apply (cancel_mono (α_ T X Y).inv).mp
  apply (tensorRightHomEquiv ((𝟙_ C) ⊗ T) X Y (T ⊗ X)).symm.injective
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ (T ⊗ X) ⊗≫ X ◁ (mate (Y := Y) b ▷ X) ⊗≫
        (b.hom ▷ (Y ⊗ X) ≫ (T ⊗ X) ◁ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ (T ⊗ X) ⊗≫ X ◁ (mate (Y := Y) b ▷ X ≫ (α_ T Y X).hom ≫
        T ◁ ε_ X Y ≫ (ρ_ T).hom) ⊗≫ b.hom := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ (T ⊗ X) ≫ (X ⊗ Y) ◁ b.inv) ⊗≫
        (X ◁ ε_ X Y) ▷ T ⊗≫ b.hom := by rw [mate_evaluation]; dsimp [mateCap]; monoidal
    _ = 𝟙 _ ⊗≫ b.inv ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ T ⊗≫ b.hom := by
      rw [← whisker_exchange]; monoidal
    _ = (λ_ T).hom ▷ X := by
      rw [ExactPairing.evaluation_coevaluation'']
      calc
        _ = 𝟙 _ ⊗≫ (b.inv ≫ b.hom) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = _ := by monoidal

set_option maxHeartbeats 1000000 in
/-- If the two crossings respect a cap, the mate on the dual test strand
is the ordinary dual of an isomorphism and is therefore invertible. -/
theorem mate_isIso {Q : C} [ExactPairing T Q] (b : X ⊗ T ≅ T ⊗ X)
    (d : X ⊗ Q ≅ Q ⊗ X)
    (h : d.inv ▷ T ≫ (α_ X Q T).hom ≫ X ◁ ε_ T Q ≫ (ρ_ X).hom =
      (α_ Q X T).hom ≫ Q ◁ b.hom ≫ (α_ Q T X).inv ≫ ε_ T Q ▷ X ≫ (λ_ X).hom) :
    IsIso (mate (Y := Y) d) := by
  let : HasRightDual X := { rightDual := Y }
  let : HasRightDual T := { rightDual := Q }
  let : HasRightDual (T ⊗ X) := hasRightDualTensor
  let : HasRightDual (X ⊗ T) := hasRightDualTensor
  let lhs := @rightAdjointMate C _ _ (X ⊗ T) (T ⊗ X) hasRightDualTensor hasRightDualTensor b.hom
  have hi : IsIso lhs := by
    refine ⟨⟨@rightAdjointMate C _ _ (T ⊗ X) (X ⊗ T) hasRightDualTensor hasRightDualTensor b.inv, ?_, ?_⟩⟩
    · dsimp only [lhs]
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    · dsimp only [lhs]
      rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  suffices lhs = mate (Y := Y) d by rw [← this]; exact hi
  have eval : lhs ▷ (X ⊗ T) ≫ ε_ (X ⊗ T) (Q ⊗ Y) =
      (Y ⊗ Q) ◁ b.hom ≫ ε_ (T ⊗ X) (Y ⊗ Q) :=
    @rightAdjointMate_comp_evaluation C _ _ (X ⊗ T) (T ⊗ X) hasRightDualTensor hasRightDualTensor b.hom
  let c := mate (Y := Y) d
  have evc : c ▷ (X ⊗ T) ≫ ε_ (X ⊗ T) (Q ⊗ Y) =
      (Y ⊗ Q) ◁ b.hom ≫ ε_ (T ⊗ X) (Y ⊗ Q) := by
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ (c ▷ X ≫ (α_ Q Y X).hom ≫ Q ◁ ε_ X Y ≫ (ρ_ Q).hom) ▷ T ⊗≫ ε_ T Q := by monoidal
      _ = 𝟙 _ ⊗≫ (Y ◁ d.inv) ▷ T ⊗≫
          (ε_ X Y ▷ (Q ⊗ T) ≫ (𝟙_ C) ◁ ε_ T Q) ⊗≫ 𝟙 _ := by
        rw [show c ▷ X ≫ _ = _ from mate_evaluation d]; dsimp [mateCap]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (d.inv ▷ T ≫ (α_ X Q T).hom ≫ X ◁ ε_ T Q ≫ (ρ_ X).hom) ⊗≫ ε_ X Y := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [h]; monoidal
  let eqv := @tensorRightHomEquiv C _ _ (Y ⊗ Q) (X ⊗ T) (Q ⊗ Y) (𝟙_ C) ExactPairing.tensor
  have hc := congrArg eqv (eval.trans evc.symm)
  apply (cancel_mono (λ_ (Q ⊗ Y)).inv).mp
  exact (show eqv (lhs ▷ (X ⊗ T) ≫ ε_ (X ⊗ T) (Q ⊗ Y)) = lhs ≫ (λ_ (Q ⊗ Y)).inv from
    @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (X ⊗ T) (Y ⊗ Q) hasRightDualTensor lhs).symm.trans
    (hc.trans (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (X ⊗ T) (Y ⊗ Q) hasRightDualTensor c))

end CatLib.RelativeHalfBraiding
