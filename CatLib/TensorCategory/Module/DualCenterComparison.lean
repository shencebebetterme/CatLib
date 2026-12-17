/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:59:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualCenterAction

/-! # Double duality and the center of a module dual

Write `D = Fun_C(M,M)` and `K : C → D*_M` for the double-dual action.
A central endofunctor has two coherent crossings, one with the translations
by `C` and one with the endofunctors in `D`. Interchanging their roles gives
a fully faithful functor `Z(D) → Z_K(D*_M)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
  [Abelian M] [Linear k M] [MonoidalLeftAction C M]
local notation "D" => DualModuleCategory C M k
local notation "DD" => DualModuleCategory D M k

instance (P : D) : PreservesFiniteColimits (actionLeft M P) := P.unmop.property.1

/-- For evaluation by the dual, the lineator of `J_D(P)` is the inverse
of the central crossing of `P`, evaluated at the module object `m`. -/
theorem centralTranslation_eval_lineator (P : Center D) (Q : D) (m : M) :
    μₗ (ModuleFunctor.centralTranslation P).toFunctor Q m = (P.2.β Q).inv.unmop.hom.hom.app m := by
  change ((𝟙 _ ≫ (P.2.β Q).inv.unmop.hom.hom.app m) ≫ 𝟙 _) = _
  simp

variable [RigidCategory C] [∀ X : C, (actionLeft M X).Linear k]
local notation "K" => doubleDualAction k C M
local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- A central endofunctor `P` acts on `M` as a dual-module functor. Its
crossing with the translation `K(X)` is the original isomorphism
`P(X ⊙ m) ≅ X ⊙ P(m)`. -/
def dualCenterComparison : Center D ⥤ RelativeCenter K :=
  centerAction (k := k) (C := D) (M := M) ⋙ RelativeCenter.restrict K

instance : (dualCenterComparison k C M).Faithful where
  map_injective h := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact congrArg (fun t => t.f.unmop.hom.hom.app m) h

instance : (dualCenterComparison k C M).Full where
  map_surjective {P Q} t := by
    let a := t.f.unmop.hom.hom
    have h : IsModuleNatTrans C (F := P.1.unmop.obj.toFunctor) (G := Q.1.unmop.obj.toFunctor) a := by
      intro X m
      have w := congrArg (fun g => g.unmop.hom.hom.app m) (t.comm X)
      change a.app _ ≫ δₗ Q.1.unmop.obj.toFunctor X m =
        δₗ P.1.unmop.obj.toFunctor X m ≫ X ⊴ₗ a.app m at w
      apply (cancel_mono (δₗ Q.1.unmop.obj.toFunctor X m)).mp
      rw [Category.assoc, w, μₗ_comp_δₗ_assoc, Category.assoc, μₗ_comp_δₗ, Category.comp_id]
    let f : P.1 ⟶ Q.1 := (ObjectProperty.homMk (show P.1.unmop.obj ⟶ Q.1.unmop.obj from ⟨a, h⟩)).mop
    refine ⟨⟨f, fun F => ?_⟩, rfl⟩
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    have w := t.f.unmop.hom.comm F m
    change μₗ (ModuleFunctor.centralTranslation P).toFunctor F m ≫ a.app _ =
      F.unmop.obj.toFunctor.map (a.app m) ≫ μₗ (ModuleFunctor.centralTranslation Q).toFunctor F m at w
    rw [centralTranslation_eval_lineator, centralTranslation_eval_lineator] at w
    let p := ((ModuleFunctor.forget.mapIso ((ObjectProperty.ι _).mapIso (P.2.β F).unmop))).app m
    let q := ((ModuleFunctor.forget.mapIso ((ObjectProperty.ι _).mapIso (Q.2.β F).unmop))).app m
    change p.inv ≫ a.app _ = F.unmop.obj.toFunctor.map (a.app m) ≫ q.inv at w
    change a.app _ ≫ q.hom = p.hom ≫ F.unmop.obj.toFunctor.map (a.app m)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using p.hom ≫= w =≫ q.hom

local notation "J" => centerAction (C := C) (M := M) (k := k)

/-- Acting twice by a central object has the same carrier and lineator
as the canonical double-dual translation `K(Z)`. -/
def doubleCenterCarrierIso (Z : Center C) :
    ((dualCenterComparison k C M).obj ((J).obj Z)).1 ≅ (K).obj Z.1 := by
  let P := ModuleFunctor.centralTranslation (M := M) ((J).obj Z)
  let T := translation (M := M) k Z.1
  let e : P.toFunctor ≅ T.toFunctor := Iso.refl _
  have h : IsModuleNatTrans D (F := P.toFunctor) (G := T.toFunctor) e.hom := by
    intro F m
    change μₗ (ModuleFunctor.centralTranslation ((J).obj Z)).toFunctor F m ≫ 𝟙 _ =
      F.unmop.obj.toFunctor.map (𝟙 _) ≫ δₗ F.unmop.obj.toFunctor Z.1 m
    rw [centralTranslation_eval_lineator, Category.comp_id, F.unmop.obj.toFunctor.map_id (Z.1 ⊙ₗ m), Category.id_comp]
    rfl
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := P) (G := T) e h
    (IsModuleNatTrans.inv (C := D) (F := P.toFunctor) (G := T.toFunctor) e h))).mop

/-- The composite of the two central actions has crossing `K(c_{Z,X})`,
conjugated by the tensorator of `K`. -/
def doubleCenterComparisonIso : J ⋙ dualCenterComparison k C M ≅ RelativeCenter.push K :=
  NatIso.ofComponents (fun Z => RelativeCenter.isoMk (doubleCenterCarrierIso k C M Z) fun X => by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ (centralActionIso Z X m).hom = (centralActionIso Z X m).hom ≫ X ⊴ₗ 𝟙 _
    simp) (fun {Z W} f => by
    apply RelativeCenter.Hom.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change f.f ⊵ₗ m ≫ 𝟙 _ = 𝟙 _ ≫ f.f ⊵ₗ m
    simp)

/-- Double duality implies that the central action is an equivalence
`Z(C) ≃ Z(Fun_C(M,M))`. The direction of the crossing on two images is
`c_{J(Z),J(W)} = J(c_{W,Z}⁻¹)` up to the tensorator. -/
theorem centerActionIsEquivalenceOfDoubleDual [(K).IsEquivalence] : (J).IsEquivalence := by
  let S := dualCenterComparison k C M
  let : (J ⋙ S).IsEquivalence :=
    Functor.isEquivalence_of_iso (doubleCenterComparisonIso k C M).symm
  let : S.EssSurj := ⟨fun Y => ⟨(J).obj ((J ⋙ S).objPreimage Y), ⟨(J ⋙ S).objObjPreimageIso Y⟩⟩⟩
  let : S.IsEquivalence := {}
  exact Functor.isEquivalence_of_comp_right J S

end CatLib.DualModuleCategory
