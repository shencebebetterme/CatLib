/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:48:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictionMonoidal
public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.CategoryTheory.Monoidal.CenterComparison
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # Restricting central translations along tensor equivalences

For a module over `B` and a tensor equivalence `e : A ⥤ B`, restriction
identifies translation by a central object of `A` with translation by its
image in the center of `B`. This identification respects all crossings.

See EGNO, *Tensor Categories*, §7.16, and Kong–Zheng,
*The center functor is fully faithful*, §3 (R965).
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal FusionCenter
open DualModuleCategory
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence]
    (M : Type*) [Category* M] [MonoidalLeftAction B M]

/-- Transport of the half-braiding agrees with the associativity
constraints of the restricted action. -/
theorem centralActionIso_hom (Z : Center A) (X : A) (m : M) :
    letI := action e M
    (centralActionIso Z X m).hom =
      (centralActionIso ((mapEquivalence e).obj Z) (e.obj X) m).hom := by
  let := action e M
  simp only [centralActionIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    mapEquivalence_crossing]
  change ((αₗ (e.obj Z.1) (e.obj X) m).inv ≫ μ e Z.1 X ⊵ₗ m) ≫
      e.map (Z.2.β X).hom ⊵ₗ m ≫ δ e X Z.1 ⊵ₗ m ≫ (αₗ (e.obj X) (e.obj Z.1) m).hom = _
  simp only [Functor.map_comp, assoc]
  rfl

variable (k : Type*) [Field k] [Abelian M] [Linear k M]
    [∀ X : B, (actionLeft M X).Linear k]
    [∀ X : B, PreservesFiniteColimits (actionLeft M X)]
local instance restrictedTranslationRex (X : A) : letI := action e M; PreservesFiniteColimits (actionLeft M X) :=
  inferInstanceAs (PreservesFiniteColimits (actionLeft M (e.obj X)))
local notation "K" => reversedFunctor (restrictionExact e M M k)
local notation "J" => centerAction A M k
local notation "L" => mapEquivalence e ⋙ centerAction B M k

/-- The comparison is the identity at every module object. -/
def restrictedTranslation (Z : Center A) :
    letI := action e M
    ((J).obj Z).1 ≅ (K).obj (((L).obj Z).1) := by
  letI := action e M
  let P := ((J).obj Z).1.unmop.obj
  let Q := ((K).obj (((L).obj Z).1)).unmop.obj
  let i : P.toFunctor ≅ Q.toFunctor := Iso.refl _
  have h : IsModuleNatTrans A i.hom := by
    intro X m
    change (centralActionIso Z X m).inv ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 _ ≫ (centralActionIso ((mapEquivalence e).obj Z) (e.obj X) m).inv
    rw [comp_id, actionHomRight_id, id_comp]
    apply (cancel_mono (centralActionIso Z X m).hom).mp
    rw [Iso.inv_hom_id, centralActionIso_hom, Iso.inv_hom_id]
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := P) (G := Q) i h
    (IsModuleNatTrans.inv (C := A) i h))).mop

/-- Change of base commutes with the central action in the module dual. -/
theorem centerAction_compare :
    letI := action e M
    letI := restrictionExact_isEquivalence e M M k
    letI : (K).IsEquivalence :=
      inferInstanceAs (reversedEquivalence (restrictionExact e M M k).asEquivalence).functor.IsEquivalence
    MonoidallyIsomorphic (J) ((L) ⋙ mapEquivalence (K)) := by
  let := action e M
  let := restrictionExact_isEquivalence e M M k
  let : (K).IsEquivalence :=
    inferInstanceAs (reversedEquivalence (restrictionExact e M M k).asEquivalence).functor.IsEquivalence
  let i : (J) ⋙ Center.forget _ ≅ ((L) ⋙ Center.forget _) ⋙ (K) :=
    NatIso.ofComponents (restrictedTranslation e M k) (by
      intro Z Y f
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change e.map f.f ⊵ₗ m ≫ 𝟙 _ = 𝟙 _ ≫ e.map f.f ⊵ₗ m
      simp)
  apply compareOver (K) (L) (J) i
  · intro Z Y
    rw [MonoidalCategory.tensorHom_def]
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change ((αₗ (e.obj Z.1) (e.obj Y.1) m).inv ≫ μ e Z.1 Y.1 ⊵ₗ m) ≫ 𝟙 _ =
      (𝟙 _ ≫ e.obj Z.1 ⊴ₗ 𝟙 _) ≫ 𝟙 _ ≫
      (αₗ (e.obj Z.1) (e.obj Y.1) m).inv ≫ (μ (mapEquivalence e) Z Y).f ⊵ₗ m
    rw [mapEquivalence_tensor, actionHomRight_id, comp_id, id_comp, id_comp, id_comp]
  intro Z S
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  let U := S.unmop.obj.toFunctor
  change 𝟙 _ ≫ 𝟙 _ ≫ μₗ U (e.obj Z.1) m =
    μₗ U (e.obj Z.1) m ≫ U.map (𝟙 _) ≫ 𝟙 _
  simp

end CatLib.RestrictAction
