/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:58:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralProductSquares

/-!
# Tensor compatibility on pure tensors

Sliding `W` and then `Z` gives two contractions whose composite goes
through `F(Z) ⊗ F(W)`. By dinaturality in the tensorator of `F`, this is
the single contraction through `F(Z ⊗ W)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.OuterActions
open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {C D E M N P : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (h : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E))
    (Z W : Center C)
local notation "z" => Sigma.fst (F.obj Z)
local notation "w" => Sigma.fst (G.obj (F.obj Z))
local notation "z'" => Sigma.fst (F.obj W)
local notation "w'" => Sigma.fst (G.obj (F.obj W))
local notation "b" m:max n:max => B.toFunctor.obj (m,n)

/-- Compatibility of the right lineator with an arbitrary multiplication
`a : X ⊗ Y ⟶ U` in the acting category. -/
@[reassoc] theorem right_mul (m : M) (n : N) (X Y U : E) (a : X ⊗ Y ⟶ U) :
    (αᵣ (b m n) X Y).inv ≫ (b m n) ⊴ᵣ a ≫ (A.rightIso m n U).hom =
      (A.rightIso m n X).hom ⊵ᵣ Y ≫ (A.rightIso m (n ⊙ᵣ X) Y).hom ≫
        (B.second m).map ((αᵣ n X Y).inv ≫ n ⊴ᵣ a) := by
  let := A.rightLinear m
  rw [(B.second m).map_comp]
  erw [μᵣ_naturality_right (B.second m) n a, μᵣ_associativity_inv_assoc (B.second m) n X Y]
  rfl

/-- Each tensorator of the composite is the tensorator of `G` followed by
the image under `G` of the tensorator of `F`. -/
theorem centralIso_tensor_leg (n : N) :
    (αₗ z z' n).hom ≫ z ⊴ₗ (h.iso (F.obj W) n).hom ≫
      μₗ (actionRight N w') z n ≫ (h.iso (F.obj Z) n).hom ⊵ᵣ w' ≫
        (αᵣ n w w').inv ≫ n ⊴ᵣ (Functor.LaxMonoidal.μ (F ⋙ G) Z W).f =
    (Functor.LaxMonoidal.μ F Z W).f ⊵ₗ n ≫ (h.iso (F.obj (Z ⊗ W)) n).hom := by
  rw [Functor.LaxMonoidal.comp_μ, Center.comp_f, actionHomRight_comp,
    ← h.tensor_action_assoc, Iso.hom_inv_id_assoc]
  exact (h.naturality_center (Functor.LaxMonoidal.μ F Z W) n).symm

/-- Multiplying two central translations through `B` is the translation of
the product, with the tensorator of `F ⋙ G` at the right endpoint. -/
theorem centralIso_tensor (m : M) (n : N) :
    (αₗ Z.1 W.1 (b m n)).inv ≫ (A.centralIso e h (Z ⊗ W) m n).hom =
      Z.1 ⊴ₗ (A.centralIso e h W m n).hom ≫ μₗ (actionRight P w') Z.1 (b m n) ≫
        (A.centralIso e h Z m n).hom ⊵ᵣ w' ≫ (αᵣ (b m n) w w').inv ≫
          (b m n) ⊴ᵣ (Functor.LaxMonoidal.μ (F ⋙ G) Z W).f := by
  let := A.leftLinear n
  apply (cancel_mono (A.rightIso m n (G.obj (F.obj (Z ⊗ W))).1).hom).mp
  simp only [Category.assoc, centralIso_right]
  erw [A.right_mul m n w w' _ (Functor.LaxMonoidal.μ (F ⋙ G) Z W).f,
    ← comp_actionHomLeft_assoc, centralIso_right, comp_actionHomLeft_assoc,
    right_contract_assoc, contract_second, outer_interchange_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, centralIso_right,
    MonoidalLeftAction.actionHomRight_comp_assoc, left_contract_assoc, contract_comp]
  erw [← μₗ_associativity_inv_assoc (B.first n) Z.1 W.1 m, first_contract]
  simp only [Category.assoc]
  erw [e.tensor_action, centralIso_tensor_leg, ← contract_dinatural]
  simp only [Category.assoc]
  rfl

end CatLib.BalancedBifunctor.OuterActions
