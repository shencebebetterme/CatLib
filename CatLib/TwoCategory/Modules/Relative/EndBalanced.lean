/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:49:00 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndActions
public import CatLib.TwoCategory.Modules.Relative.EndBalance

/-! # Balancing over the center

After evaluation on pure tensors the balancing axioms reduce to those
of the original pairing, via the module comparisons for evaluation.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction endLeftAction endRightAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 420000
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
local notation "b" m:max n:max => (B).obj (m,n)
local notation "a" F:max G:max m:max n:max => (endTensorApp T F G m n).hom

/-- The comparison between the restricted actions of the middle center. -/
abbrev balancing (F : M.endCat) (Z : Center D) (G : N.endCat) :
    (J).obj (F ⊙ᵣ Z, G) ≅ (J).obj (F, Z ⊙ₗ G) := endBalance T F Z G

@[reassoc] theorem endBalance_pure (F : M.endCat) (Z : Center D) (G : N.endCat)
    (m : M.carrier) (n : N.carrier) :
    (P.eval (b m n)).map (balancing T F Z G).hom ≫ a F (Z ⊙ₗ G) m n =
      a (F ⊙ᵣ Z) G m n ≫ (B).map ((M.endRightIso m F Z).hom ×ₘ 𝟙 ((N.eval n).obj G)) ≫
        ((W).balance ((M.eval m).obj F) Z.1 ((N.eval n).obj G)).hom :=
  endBalance_app T F Z G m n

@[reassoc] theorem endMap_pure {F F' : M.endCat} {G G' : N.endCat}
    (f : F ⟶ F') (g : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    (P.eval (b m n)).map ((J).map (f ×ₘ g)) ≫ a F' G' m n =
      a F G m n ≫ (B).map ((M.eval m).map f ×ₘ (N.eval n).map g) :=
  endTensorMap_app T f g m n

theorem endBalance_naturality {F F' : M.endCat} {G G' : N.endCat} {Z Z' : Center D}
    (f : F ⟶ F') (g : Z ⟶ Z') (h : G ⟶ G') :
    (J).map ((f ⊙ᵣₘ g) ×ₘ h) ≫ (balancing T F' Z' G').hom =
      (balancing T F Z G).hom ≫ (J).map (f ×ₘ (g ⊙ₗₘ h)) := by
  apply end_ext_on_pairs T
  intro m n
  apply (cancel_mono (a F' (Z' ⊙ₗ G') m n)).mp
  rw [(P.eval _).map_comp, (P.eval _).map_comp, assoc, assoc, endMap_pure, endBalance_pure,
    endMap_pure_assoc, endBalance_pure_assoc T F Z G, endLeft_map]
  erw [← (W).naturality ((M.eval m).map f) g.f ((N.eval n).map h),
    ← (B).map_comp_assoc, ← (B).map_comp_assoc]
  simp only [prod_comp, endRight_map, comp_id, id_comp]

theorem endBalance_unit (F : M.endCat) (G : N.endCat) :
    (balancing T F (𝟙_ _) G).hom ≫ (J).map (𝟙 F ×ₘ (λₗ[Center D] G).hom) =
      (J).map ((ρᵣ[Center D] F).hom ×ₘ 𝟙 G) := by
  apply end_ext_on_pairs T
  intro m n
  apply (cancel_mono (a F G m n)).mp
  rw [(P.eval _).map_comp, assoc, endMap_pure, endMap_pure, endBalance_pure_assoc T F (𝟙_ _) G,
    endLeft_unit, (M.eval m).map_id, (N.eval n).map_id]
  erw [(W).unit, ← (B).map_comp]
  simp only [prod_comp, endRight_unit, id_comp]

theorem endBalance_assoc (F : M.endCat) (X Y : Center D) (G : N.endCat) :
    (J).map ((αᵣ F X Y).hom ×ₘ 𝟙 G) ≫ (balancing T (F ⊙ᵣ X) Y G).hom ≫
      (balancing T F X (Y ⊙ₗ G)).hom =
    (balancing T F (X ⊗ Y) G).hom ≫ (J).map (𝟙 F ×ₘ (αₗ X Y G).hom) := by
  apply end_ext_on_pairs T
  intro m n
  apply (cancel_mono (a F (X ⊙ₗ Y ⊙ₗ G) m n)).mp
  let c := (N.eval n).obj G
  have w := (W).naturality (M.endRightIso m F X).hom (𝟙 Y.1) (𝟙 c)
  rw [MonoidalRightAction.actionHom_id, id_actionHom, actionHomRight_id] at w
  rw [(P.eval _).map_comp, (P.eval _).map_comp, (P.eval _).map_comp, assoc, assoc, assoc,
    endMap_pure, endBalance_pure, endBalance_pure_assoc T (F ⊙ᵣ X) Y G,
    endMap_pure_assoc, endBalance_pure_assoc T F (X ⊗ Y) G, endLeft_assoc,
    (M.eval m).map_id, (N.eval n).map_id]
  erw [← reassoc_of% w, ← (B).map_comp_assoc, ← (B).map_comp_assoc]
  simp only [prod_comp, endRight_assoc, id_comp, assoc]
  erw [← (W).associativity ((M.eval m).obj F) X.1 Y.1 c, ← (B).map_comp_assoc, prod_comp, id_comp]
  rfl

/-- The exterior tensor, balanced over the middle Drinfeld center. -/
def endBalanced : BalancedBifunctor (Center D) M.endCat N.endCat P.endCat where
  toFunctor := J
  balance := balancing T
  naturality := endBalance_naturality T
  associativity := endBalance_assoc T
  unit := endBalance_unit T


attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd

/-- This is an object of the category representing balanced right exact bifunctors. -/
def endRexBalanced {C D E : Type v} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{v,v} k C D} {N : FiniteBimoduleCategory.{v,v} k D E}
    {P : FiniteBimoduleCategory.{v,v} k C E}
    (T : BimoduleTensorProduct.{v,v} k C D E M.carrier N.carrier P.carrier) :
    RightExactBalancedFunctor (Center D) M.endCat N.endCat P.endCat k :=
  ⟨endBalanced T, endTensor_bilinear T⟩

end CatLib.FiniteBimoduleCategory
