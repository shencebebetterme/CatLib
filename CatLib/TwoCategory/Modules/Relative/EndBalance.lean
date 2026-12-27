/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:41:17 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MiddleExchange
public import CatLib.TwoCategory.Modules.Relative.EndTensorator
public import CatLib.TensorCategory.Module.BalancedChange

/-! # Balancing the exterior tensor of bimodule endofunctors

The middle exchange, whiskered with the two given endofunctors, is
the balancing. Its component on a pure tensor is the inverse right
lineator of the first functor followed by the original balancing.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "W" => T.tensor.obj
local notation "X" Z:max => (M.centerRight.obj Z).1
local notation "Y" Z:max => (N.centerLeft.obj Z).1
local notation "b" m:max n:max => (B).obj (m,n)
local notation "x₀" Z:max => ((X Z), 𝟙_ N.endCat)
local notation "y₀" Z:max => (𝟙_ M.endCat, (Y Z))
open Functor.LaxMonoidal Functor.Monoidal

/-- Balancing over the middle center, in functional composition order. -/
def endBalance (F : M.endCat) (Z : Center D) (G : N.endCat) :
    (J).obj (F ⊗ X Z, G) ≅ (J).obj (F, Y Z ⊗ G) :=
  (J).mapIso (((M.centerRight.obj Z).2.β F).symm.prod (λ_ G).symm) ≪≫
    (μIso (J) (x₀ Z) (F,G)).symm ≪≫
      whiskerRightIso (middleExchange T Z) ((J).obj (F,G)) ≪≫
        μIso (J) (y₀ Z) (F,G) ≪≫
          (J).mapIso ((λ_ F).prod (Iso.refl _))

local notation "U₀" a:max => P.underlying.obj ((J).obj a)

set_option maxHeartbeats 550000 in
@[reassoc] theorem endBalance_app (F : M.endCat) (Z : Center D) (G : N.endCat)
    (m : M.carrier) (n : N.carrier) :
    (P.eval (b m n)).map (endBalance T F Z G).hom ≫ (endTensorApp T F (Y Z ⊗ G) m n).hom =
      (endTensorApp T (F ⊗ X Z) G m n).hom ≫
        (B).map ((M.eval m).map ((M.centerRight.obj Z).2.β F).inv ×ₘ 𝟙 ((N.eval n).obj G)) ≫
        ((W).balance ((M.eval m).obj F) Z.1 ((N.eval n).obj G)).hom := by
  let a := (M.eval m).obj F
  let c := (N.eval n).obj G
  let j := (endTensorApp T F G m n).hom
  let p := b m n
  let i := (P.eval p)
  have hr :
      i.map ((J).map ((λ_ F).hom ×ₘ 𝟙 (Y Z ⊗ G))) ≫ (endTensorApp T F (Y Z ⊗ G) m n).hom =
        (endTensorApp T (𝟙_ _ ⊗ F) (Y Z ⊗ G) m n).hom := by
    have hr := endTensorMap_app T (λ_ F).hom (𝟙 (Y Z ⊗ G)) m n
    change _ = _ ≫ (B).map (𝟙 (a, Z.1 ⊙ₗ c)) at hr
    rw [(B).map_id, comp_id] at hr
    exact hr
  have hnat := (P.underlying.map (middleExchange T Z).hom).naturality j
  dsimp only [endBalance, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    Iso.prod_hom, Iso.refl_hom, μIso_hom, μIso_inv, whiskerRightIso_hom]
  simp only [(P.eval (b m n)).map_comp, assoc]
  erw [hr, endTensor_tensor_app T (y₀ Z) (F,G) m n]
  change _ ≫ _ ≫ (P.underlying.map (middleExchange T Z).hom).app ((U₀ (F,G)).obj p) ≫
    (U₀ (y₀ Z)).map j ≫ _ = _
  rw [← reassoc_of% hnat]
  erw [middleExchange_app T Z a c, ← endTensor_tensor_app_assoc T (x₀ Z) (F,G) m n,
    ← (P.eval p).map_comp_assoc (Functor.OplaxMonoidal.δ (J) (x₀ Z) (F,G)) (μ (J) (x₀ Z) (F,G)),
    δ_μ, (P.eval p).map_id, id_comp, endTensorMap_app_assoc T ((M.centerRight.obj Z).2.β F).inv (λ_ G).inv m n]
  rfl
theorem end_ext_on_pairs {X₁ X₂ : P.endCat} {f g : X₁ ⟶ X₂}
    (h : ∀ m n, (P.eval (b m n)).map f = (P.eval (b m n)).map g) : f = g := by
  apply P.eval_ext
  have a : P.underlying.map f = P.underlying.map g :=
    (S).ext_on_pairs (P.underlying_rightExact X₁) (P.underlying_rightExact X₂)
      (fun x => h x.1 x.2)
  exact fun p => NatTrans.congr_app a p

end CatLib.FiniteBimoduleCategory
