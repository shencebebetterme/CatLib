/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:02:49 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ProductChange
public import CatLib.TensorCategory.Module.BimoduleProductMap
public import CatLib.TensorCategory.Module.RegularCentralComparison
public import CatLib.TensorCategory.Module.CentralTranslationTensor
public import CatLib.TwoCategory.Modules.Relative.LeftUnit

/-! # The center comparisons of the two regular bimodule products

The half-braiding is the translation on the regular bimodule. The two action
axioms for a central translation are exactly the realization squares of the
left and right unit comparisons on the center.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u z

/-- The regular half-braiding indexed by the identity of the source center. -/
def CentralTranslationComparison.regularIdentity (C : Type*) [Category* C] [MonoidalCategory C] :
    CentralTranslationComparison C (𝟭 (Center C) ⋙ CenterOpposite.functor C) where
  iso := (regular C).iso
  naturality := (regular C).naturality
  naturality_center := (regular C).naturality_center
  left := (regular C).left
  right := (regular C).right
  tensor Z W m := by
    simp only [comp_μ, id_μ, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (regular C).tensor Z W m

namespace FiniteSemisimpleBimoduleCategory
variable {k : Type u} [Field k] {C D : Type z}
    [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {F : Center C ⥤ Center D} [F.Monoidal]
    (a : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))

local notation "L" => M.regularLeftProduct
local notation "R" => M.regularRightProduct
local notation "X" => CentralTranslationComparison.regularIdentity C
local notation "Y" => CentralTranslationComparison.regularIdentity D

/-- Multiplication by the left unit induces the left unitor of center functors. -/
theorem regularLeft_realizes :
    BimoduleTensorProduct.Realizes (M := regular k C) (N := M) (P := M)
      (F := 𝟭 (Center C)) (L) (X) a a F.leftUnitor := by
  intro Z c m
  change C at c
  change ((L).outer.centralIso (F := 𝟭 (Center C)) (X) a Z c m).hom ≫
      (c ⊙ₗ m) ⊴ᵣ 𝟙 _ = (a.iso Z (c ⊙ₗ m)).hom
  erw [MonoidalRightAction.actionHomRight_id, Category.comp_id]
  apply (cancel_mono ((L).outer.rightIso c m (F.obj Z).1).hom).mp
  erw [BalancedBifunctor.OuterActions.centralIso_right, a.left]
  change (αₗ Z.1 c m).inv ≫ ((Z.2.β c).hom ⊙ₗₘ 𝟙 m) ≫ (αₗ c Z.1 m).hom ≫
      (𝟙 c ⊙ₗₘ (a.iso Z m).hom) =
    ((_ ≫ _ ≫ _) ≫ _ ≫ μₗ (MonoidalRightAction.actionRight M.carrier (F.obj Z).1) c m) ≫
      δₗ (MonoidalRightAction.actionRight M.carrier (F.obj Z).1) c m
  erw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHom, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, μₗ_comp_δₗ, Category.comp_id]
  rfl

/-- Multiplication by the right unit induces the right unitor of center functors. -/
theorem regularRight_realizes :
    BimoduleTensorProduct.Realizes (M := M) (N := regular k D) (P := M)
      (G := 𝟭 (Center D)) (R) a (Y) a F.rightUnitor := by
  intro Z m d
  change D at d
  change ((R).outer.centralIso (G := 𝟭 (Center D)) a (Y) Z m d).hom ≫
      (m ⊙ᵣ d) ⊴ᵣ 𝟙 _ = (a.iso Z (m ⊙ᵣ d)).hom
  erw [MonoidalRightAction.actionHomRight_id, Category.comp_id]
  apply (cancel_mono ((R).outer.rightIso m d (F.obj Z).1).hom).mp
  erw [BalancedBifunctor.OuterActions.centralIso_right]
  change μₗ (MonoidalRightAction.actionRight M.carrier d) Z.1 m ≫
      ((a.iso Z m).hom ⊙ᵣₘ 𝟙 d) ≫ (αᵣ m (F.obj Z).1 d).inv ≫
        (𝟙 m ⊙ᵣₘ ((F.obj Z).2.β d).hom) = _ ≫ (αᵣ m d (F.obj Z).1).inv
  rw [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHom]
  exact (a.right_action Z d m).symm

end FiniteSemisimpleBimoduleCategory

namespace FiniteSemisimpleBimoduleCategory
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type z} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{z,u} k C D}

/-- One can choose the equivalence to a different representative, in
particular the regular bimodule, so that it respects a specified translation. -/
theorem HasInverse.exists_equivalence_preserving (p : M.HasInverse)
    {G : Center C ⥤ Center Dᴹᵒᵖ} [G.Monoidal]
    (a : CentralTranslationComparison M.carrier G) (b : CentralTranslationComparison N.carrier G)
    (J : BimoduleCategoryEquivalence C D M.carrier N.carrier) :
    ∃ K : BimoduleCategoryEquivalence C D M.carrier N.carrier, a.PreservedBy b K.functor := by
  let ff := J.toEquivalence.fullyFaithfulFunctor
  obtain ⟨I,h⟩ := p.exists_translation_equivalence a (b.pull J.functor ff)
  exact ⟨I.trans J, h.comp (b.pull_preservedBy J.functor ff)⟩

end FiniteSemisimpleBimoduleCategory

namespace BimoduleTensorProduct.Realizes
open FiniteSemisimpleBimoduleCategory
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type z} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M P : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {F H : Center C ⥤ Center D} [F.Monoidal] [H.Monoidal]
    {a : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)}
    {x : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor D)}
    [M.rightActionDual.IsEquivalence]

local instance regularDual (C : Type z) [Category.{u} C] [FusionCategory k C] :
    (FiniteSemisimpleBimoduleCategory.regular k C).rightActionDual.IsEquivalence := regular_hasInverse.rightActionDual_isEquivalence

local instance idMonoidal : (Iso.refl F).hom.IsMonoidal :=
  inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))

omit [IsAlgClosed k] [CharZero k] in
private theorem identity_preserved (a : CentralTranslationComparison M.carrier
    (F ⋙ CenterOpposite.functor D)) :
    a.PreservedBy (reindexTranslation a (Iso.refl F)) (BimoduleFunctor.id C D M.carrier) := by
  intro Z m
  change 𝟙 _ ≫ (a.iso Z m).hom = ((reindexTranslation a (Iso.refl F)).iso Z m).hom ≫ 𝟙 _
  have h := reindexTranslation_app a (Iso.refl F) Z m
  change _ ≫ m ⊴ᵣ 𝟙 _ = _ at h
  erw [MonoidalRightAction.actionHomRight_id] at h
  erw [Category.id_comp]
  exact h.symm

/-- The left unit square commutes precisely when its center comparison
is obtained by evaluating the unit map before crossing the module. -/
theorem leftUnit_iff {E : FiniteSemisimpleBimoduleCategory.{z,u} k C C}
    {I : Center C ⥤ Center C} [I.Monoidal]
    {e : CentralTranslationComparison E.carrier (I ⋙ CenterOpposite.functor C)}
    {T : BimoduleTensorProduct.{u,z} k C C D E.carrier M.carrier P.carrier}
    {v : I ⋙ F ≅ H} (ht : T.Realizes e a x v) (p : M.HasInverse)
    (α : I ≅ 𝟭 (Center C)) (γ : H ≅ F) [α.hom.IsMonoidal] [γ.hom.IsMonoidal]
    (J : BimoduleCategoryEquivalence C C E.carrier (FiniteSemisimpleBimoduleCategory.regular k C).carrier)
    (K : BimoduleCategoryEquivalence C D P.carrier M.carrier)
    (hJ : e.PreservedBy (reindexTranslation (P := FiniteSemisimpleBimoduleCategory.regular k C)
      (CentralTranslationComparison.regularIdentity C) α) J.functor)
    (hK : x.PreservedBy (reindexTranslation a γ) K.functor) :
    T.IsProductMap M.regularLeftProduct J (.refl C D M.carrier) K ↔
      ∀ Z, v.hom.app Z ≫ γ.hom.app Z = F.map (α.hom.app Z) := by
  let L := BimoduleCategoryEquivalence.refl C D M.carrier
  let := E.functor_linear (FiniteSemisimpleBimoduleCategory.regular k C) J.functor
  let := M.functor_linear M L.functor
  let := P.functor_linear M K.functor
  refine (ht.change_iff (regularLeft_realizes a) p α (Iso.refl F) γ J L K hJ
    (identity_preserved a) hK).trans ?_
  constructor
  · intro h Z
    have q := NatTrans.congr_app h Z
    change _ = F.map (α.hom.app Z) ≫ 𝟙 _ ≫ 𝟙 _ at q
    rwa [Category.comp_id, Category.comp_id] at q
  · intro h
    apply NatTrans.ext
    funext Z
    change v.hom.app Z ≫ γ.hom.app Z = F.map (α.hom.app Z) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, h]

/-- The right unit square commutes precisely when its center comparison
is obtained by evaluating the unit map after crossing the module. -/
theorem rightUnit_iff {E : FiniteSemisimpleBimoduleCategory.{z,u} k D D}
    {I : Center D ⥤ Center D} [I.Monoidal]
    {e : CentralTranslationComparison E.carrier (I ⋙ CenterOpposite.functor D)}
    {T : BimoduleTensorProduct.{u,z} k C D D M.carrier E.carrier P.carrier}
    {v : F ⋙ I ≅ H} (ht : T.Realizes a e x v) (p : M.HasInverse)
    (β : I ≅ 𝟭 (Center D)) (γ : H ≅ F) [β.hom.IsMonoidal] [γ.hom.IsMonoidal]
    (L : BimoduleCategoryEquivalence D D E.carrier (FiniteSemisimpleBimoduleCategory.regular k D).carrier)
    (K : BimoduleCategoryEquivalence C D P.carrier M.carrier)
    (hL : e.PreservedBy (reindexTranslation (P := FiniteSemisimpleBimoduleCategory.regular k D)
      (CentralTranslationComparison.regularIdentity D) β) L.functor)
    (hK : x.PreservedBy (reindexTranslation a γ) K.functor) :
    T.IsProductMap M.regularRightProduct (.refl C D M.carrier) L K ↔
      ∀ Z, v.hom.app Z ≫ γ.hom.app Z = β.hom.app (F.obj Z) := by
  let J := BimoduleCategoryEquivalence.refl C D M.carrier
  let := E.functor_linear (FiniteSemisimpleBimoduleCategory.regular k D) L.functor
  let := M.functor_linear M J.functor
  let := P.functor_linear M K.functor
  refine (ht.change_iff (regularRight_realizes a) p (Iso.refl F) β γ J L K
    (identity_preserved a) hL hK).trans ?_
  constructor
  · intro h Z
    have q := NatTrans.congr_app h Z
    change _ = I.map (𝟙 _) ≫ β.hom.app (F.obj Z) ≫ 𝟙 _ at q
    rwa [I.map_id, Category.id_comp, Category.comp_id] at q
  · intro h
    apply NatTrans.ext
    funext Z
    change v.hom.app Z ≫ γ.hom.app Z = I.map (𝟙 _) ≫ β.hom.app (F.obj Z) ≫ 𝟙 _
    rw [I.map_id, Category.id_comp, Category.comp_id, h]

end BimoduleTensorProduct.Realizes
end CatLib
