/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:09:20 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedUnits
public import CatLib.TwoCategory.Modules.Relative.UnitDensity

/-! # The comparison between the two unitors at the regular bimodule

Both unitors at the regular bimodule implement the tensor product.
Their balanced comparison gives an invertible bimodule transformation.
Its whiskerings on either side satisfy the two double-unit triangles.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
universe u v

namespace TensorSquare
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P Q : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    {T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier}
    {U : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier Q.carrier}
    {H : P ⟶ Q} (i : T.tensor.obj.postcompose H.obj.toFunctor ≅ U.tensor.obj)
    (hi : BalancedBifunctor.IsLinearIso (T.outer.postcompose H.obj) U.outer i)

/-- A linear balanced comparison defines a balanced square over identities. -/
theorem ofLinearIso_balanced : (ofLinearIso i hi).Balanced := by
  intro m z n
  unfold BalancedBifunctor.contract
  change _ = _ ≫ U.tensor.obj.toFunctor.map (𝟙 _) ≫ _ ≫ U.tensor.obj.toFunctor.map (𝟙 _)
  rw [U.tensor.obj.toFunctor.map_id, U.tensor.obj.toFunctor.map_id, Category.id_comp, Category.comp_id]
  exact i.hom.comm m z n

end TensorSquare

section
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (C : Type (u+1))
    [Category.{u} C] [FusionCategory k C]

local notation "R" => regular k C
local notation "L" => TensorSquare.ofLinearIso (R).relativeLeftUnitorIso (R).relativeLeftUnitor_linear

/-- Both actions on the regular bimodule have the same outer lineators. -/
theorem regularRightUnitor_linear_left :
    BalancedBifunctor.IsLinearIso
      (((R).relativeTensor (R)).outer.postcompose (R).relativeRightUnitor.hom.obj)
      (R).regularLeftTensor.outer (R).relativeRightUnitorIso where
  left x m n := (R).relativeRightUnitor_linear.left x m n
  right (y : C) (m n : C) := by
    refine ((R).relativeRightUnitor_linear.right y m n).trans (congrArg (_ ≫ ·) ?_)
    change (α_ m n y).hom = _
    apply (cancel_epi (α_ m n y).inv).mp
    rw [Iso.inv_hom_id]
    exact (μₗ_comp_δₗ (MonoidalRightAction.actionRight C y) m n).symm

/-- Express the right unitor as a square over the left regular pairing. -/
def rightUnitAtRegularSquare :
    TensorSquare ((R).relativeTensor (R)) (R).regularLeftTensor (𝟙 (R)) (𝟙 (R))
      (R).relativeRightUnitor.hom :=
  TensorSquare.ofLinearIso (R).relativeRightUnitorIso (regularRightUnitor_linear_left k C)

theorem rightUnitAtRegularSquare_balanced : (rightUnitAtRegularSquare k C).Balanced := by
  unfold rightUnitAtRegularSquare
  apply TensorSquare.ofLinearIso_balanced

local notation "P" => rightUnitAtRegularSquare k C

/-- The canonical comparison of the two unitors at the regular bimodule. -/
def relativeUnitorComparison : (R).relativeLeftUnitor.hom ≅ (R).relativeRightUnitor.hom :=
  (L).comparison (P) (TensorSquare.ofLinearIso_balanced _ (R).relativeLeftUnitor_linear)
    (rightUnitAtRegularSquare_balanced k C)

/-- On a pure pair the comparison identifies the two evaluations with the same tensor. -/
@[reassoc] theorem relativeUnitorComparison_pure (x y : C) :
    (relativeUnitorComparison k C).hom.hom.hom.app ((R).exterior (R) x y) ≫
      ((R).relativeRightUnitor_pure x y).hom = ((R).relativeLeftUnitor_pure x y).hom :=
  (L).comparison_hom_app (P) (TensorSquare.ofLinearIso_balanced _ (R).relativeLeftUnitor_linear)
    (rightUnitAtRegularSquare_balanced k C) x y

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A B : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [FusionCategory k A] [FusionCategory k B]

namespace MarkedFamily.Cell
variable {I : Type*}
local infixl:71 " ⊠ " => MarkedFamily.tensor
local infixr:65 " ⋆ " => Arrow.comp
local infixl:71 " ⊡ " => Arrow.tensor
local notation "ι" => Arrow.id
local notation "α" => Arrow.assoc
local notation "ℓ" => Arrow.leftUnit
local notation "r" => Arrow.rightUnit
local notation "U" => MarkedFamily.unit k I

/-- At the marked point, comparison reduces to equality of the unitors at the tensor unit. -/
def unitorComparison (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (I : Type*) (A : Type (u+1)) [Category.{u} A] [FusionCategory k A] :
    Cell (ℓ (MarkedFamily.unit k I A)) (r (MarkedFamily.unit k I A)) where
  iso := relativeUnitorComparison k A
  comm _ := by
    let R := regular k A
    change _ ≫ (R.relativeRightUnitor_pure (𝟙_ A) (𝟙_ A)).hom ≫ (ρ_ (𝟙_ A)).hom =
      (R.relativeLeftUnitor_pure (𝟙_ A) (𝟙_ A)).hom ≫ (λ_ (𝟙_ A)).hom
    erw [relativeUnitorComparison_pure_assoc, unitors_equal]
    rfl

variable (M : MarkedFamily k I A B)

/-- Remove two left units by the left triangle, then compare unitors. -/
def leftDoubleUnit :
    Cell ((α ((U) A) ((U) A) M ⋆ ℓ ((U) A ⊠ M)) ⋆ ℓ M)
      (r ((U) A) ⊡ ι M ⋆ ℓ M) :=
  ((leftTriangle ((U) A) M).trans ((unitorComparison k I A).tensor (refl (ι M)))).post (ℓ M)

/-- Remove two left units by naturality of the left unitor and the middle triangle. -/
def leftDoubleUnitViaMiddle :
    Cell ((α ((U) A) ((U) A) M ⋆ ℓ ((U) A ⊠ M)) ⋆ ℓ M)
      (r ((U) A) ⊡ ι M ⋆ ℓ M) :=
  (assoc _ _ _).trans (((leftUnitNatural (ℓ M)).symm.pre (α ((U) A) ((U) A) M)).trans
    ((assoc _ _ _).symm.trans ((triangle ((U) A) M).symm.post (ℓ M))))

/-- Remove two right units by the right triangle and the comparison of unitors. -/
def rightDoubleUnit :
    Cell (r (M ⊠ (U) B) ⋆ r M)
      ((α M ((U) B) ((U) B) ⋆ ι M ⊡ ℓ ((U) B)) ⋆ r M) :=
  ((rightTriangle M ((U) B)).trans
    (((refl (ι M)).tensor (unitorComparison k I B).symm).pre (α M ((U) B) ((U) B)))).post (r M)

/-- Remove two right units by naturality of the right unitor and the middle triangle. -/
def rightDoubleUnitViaMiddle :
    Cell (r (M ⊠ (U) B) ⋆ r M)
      ((α M ((U) B) ((U) B) ⋆ ι M ⊡ ℓ ((U) B)) ⋆ r M) :=
  (rightUnitNatural (r M)).symm.trans ((triangle M ((U) B)).post (r M))

end MarkedFamily.Cell

open scoped MonoidalLeftAction MonoidalRightAction

variable (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    {Z : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B}

local infixl:71 " ⊠ " => relativeProduct
local notation "U" => regular k
local notation "T" M:max N:max => (relativeTensor M N).tensor.obj
local notation "pt" M:max N:max m:max n:max => exterior M N m n

/-- Move the middle regular input to the right, keeping the first factor fixed. -/
def reduceRegularMiddleLeft (x y : A) (m : M.carrier) :
    pt ((U) A ⊠ (U) A) M (pt ((U) A) ((U) A) x y) m ≅
      pt ((U) A ⊠ (U) A) M (pt ((U) A) ((U) A) x (𝟙_ A)) (y ⊙ₗ m) :=
  ((T ((U) A ⊠ (U) A) M).first m).mapIso
    (((T ((U) A) ((U) A)).second x).mapIso (λ_ y).symm ≪≫
      ((((U) A).relativeTensor ((U) A)).outer.rightIso x (𝟙_ A) y).symm) ≪≫
    (T ((U) A ⊠ (U) A) M).balance (pt ((U) A) ((U) A) x (𝟙_ A)) y m

/-- Detect cells from the product with two regular left factors. -/
theorem doubleUnitLeft_ext {F G : (U) A ⊠ (U) A ⊠ M ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m, a.hom.hom.app (pt ((U) A ⊠ (U) A) M (pt ((U) A) ((U) A) (𝟙_ A) (𝟙_ A)) m) =
      b.hom.hom.app (pt ((U) A ⊠ (U) A) M (pt ((U) A) ((U) A) (𝟙_ A) (𝟙_ A)) m)) : a = b := by
  apply ((U) A).tripleUnitFirst_ext M
  intro y m
  let e := M.reduceRegularMiddleLeft (𝟙_ A) y m
  apply (cancel_mono (G.obj.toFunctor.map e.hom)).mp
  rw [← a.hom.hom.naturality, ← b.hom.hom.naturality]
  exact congrArg (_ ≫ ·) (h ((show A from y) ⊙ₗ m))

/-- Detect cells from the product with two regular right factors. -/
theorem doubleUnitRight_ext {F G : M ⊠ (U) B ⊠ (U) B ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m, a.hom.hom.app (pt (M ⊠ (U) B) ((U) B) (pt M ((U) B) m (𝟙_ B)) (𝟙_ B)) =
      b.hom.hom.app (pt (M ⊠ (U) B) ((U) B) (pt M ((U) B) m (𝟙_ B)) (𝟙_ B))) : a = b := by
  apply M.tripleUnitThird_ext ((U) B)
  intro m y
  let e := ((T (M ⊠ (U) B) ((U) B)).first (𝟙_ B)).mapIso (M.reduceRegularRight m y)
  apply (cancel_mono (G.obj.toFunctor.map e.hom)).mp
  rw [← a.hom.hom.naturality, ← b.hom.hom.naturality]
  exact congrArg (_ ≫ ·) (h (m ⊙ᵣ (show B from y)))

open MarkedFamily

/-- Removing two left units using the comparison agrees with the middle triangle. -/
theorem relativeLeftDoubleUnitCoherence :
    let a : MarkedFamily k M.carrier A B := ⟨M, id⟩
    (Cell.leftDoubleUnit a).iso = (Cell.leftDoubleUnitViaMiddle a).iso := by
  intro a
  apply Iso.ext
  apply M.doubleUnitLeft_ext
  exact (Cell.leftDoubleUnit a).app_eq (Cell.leftDoubleUnitViaMiddle a)

/-- Removing two right units using the comparison agrees with the middle triangle. -/
theorem relativeRightDoubleUnitCoherence :
    let a : MarkedFamily k M.carrier A B := ⟨M, id⟩
    (Cell.rightDoubleUnit a).iso = (Cell.rightDoubleUnitViaMiddle a).iso := by
  intro a
  apply Iso.ext
  apply M.doubleUnitRight_ext
  exact (Cell.rightDoubleUnit a).app_eq (Cell.rightDoubleUnitViaMiddle a)

end CatLib.FiniteSemisimpleBimoduleCategory
