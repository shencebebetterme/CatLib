/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:22:07 +08:00
-/
module

public import CatLib.TensorCategory.DeligneMultiplication
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Computing the center on exterior test objects (EGNO 8.6.3)

A half-braiding on a monoidal Deligne product is determined by its tests
on exterior objects. The universal property extends its components, and
testing one variable at a time extends the hexagon. This does not require
a semisimple category or projective generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct

open CategoryTheory MonoidalCategory Functor.Monoidal
open RelativeHalfBraiding MultiringCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalCategory P] [MonoidalPreadditive P] [MultiringCategory k P]
    (T : DeligneTensorProduct.{v,u} k C D P) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj

section Diagrams
variable {X : P} (a : tensorLeft X ≅ tensorRight X)

/-- The composite side of the hexagon, natural in the first test object. -/
def crossFirst (V : P) :
    tensorRight V ⋙ tensorLeft X ⟶ tensorRight V ⋙ tensorRight X where
  app U := (crossTests (a.app U) (a.app V)).hom
  naturality {U U'} f := by
    change X ◁ (f ▷ V) ≫ _ = _ ≫ (f ▷ V) ▷ X
    have h : X ◁ f ≫ a.hom.app U' = a.hom.app U ≫ f ▷ X := a.hom.naturality f
    simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.app_hom]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h,
      comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left]
    simp only [Category.assoc]

/-- The composite side of the hexagon, natural in the second test object. -/
def crossSecond (U : P) :
    tensorLeft U ⋙ tensorLeft X ⟶ tensorLeft U ⋙ tensorRight X where
  app V := (crossTests (a.app U) (a.app V)).hom
  naturality {V V'} f := by
    change X ◁ (U ◁ f) ≫ _ = _ ≫ (U ◁ f) ▷ X
    have h : X ◁ f ≫ a.hom.app V' = a.hom.app V ≫ f ▷ X := a.hom.naturality f
    simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.app_hom]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h,
      whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle]
    simp only [Category.assoc]

omit [MonoidalCategory C] [MonoidalCategory D] [T.tensor.obj.Monoidal] in
/-- The hexagon on an arbitrary pair follows from the exterior pairs. -/
theorem hexagon_of_exterior
    (h : ∀ U V : C × D, a.hom.app ((J).obj U ⊗ (J).obj V) =
      (crossTests (a.app ((J).obj U)) (a.app ((J).obj V))).hom) (U V : P) :
    a.hom.app (U ⊗ V) = (crossTests (a.app U) (a.app V)).hom := by
  have he (Y : C × D) : Functor.whiskerLeft (tensorLeft ((J).obj Y)) a.hom =
      crossSecond a ((J).obj Y) :=
    T.hom_ext (rightExactLinear_comp k P (tensorLeft_rex k _) (tensorLeft_rex k _))
      (rightExactLinear_comp k P (tensorLeft_rex k _) (tensorRight_rex k _)) (h Y)
  have hv : Functor.whiskerLeft (tensorRight V) a.hom = crossFirst a V :=
    T.hom_ext (rightExactLinear_comp k P (tensorRight_rex k _) (tensorLeft_rex k _))
      (rightExactLinear_comp k P (tensorRight_rex k _) (tensorRight_rex k _))
      (fun Y ↦ NatTrans.congr_app (he Y) V)
  exact NatTrans.congr_app hv U

end Diagrams

/-- Extend the crossing as an isomorphism of right exact linear functors. -/
def deligneCrossing {X : P} (b : RelativeHalfBraiding (J) X) :
    tensorLeft X ≅ tensorRight X :=
  T.extendIso (tensorLeft_rex k X) (tensorRight_rex k X)
    (NatIso.ofComponents b.β (fun f ↦ b.naturality f))

@[simp] theorem deligneCrossing_app {X : P} (b : RelativeHalfBraiding (J) X) (U : C × D) :
    (T.deligneCrossing b).hom.app ((J).obj U) = (b.β U).hom :=
  T.extendHom_app _ _ _ U

/-- A relative half-braiding along the exterior functor extends to the
whole Deligne product. -/
def extendHalfBraiding {X : P} (b : RelativeHalfBraiding (J) X) : HalfBraiding X where
  β := (T.deligneCrossing b).app
  naturality f := (T.deligneCrossing b).hom.naturality f
  monoidal := by
    apply T.hexagon_of_exterior (T.deligneCrossing b)
    intro U V
    apply (cancel_mono ((μIso (J) U V).hom ▷ X)).mp
    have nat := ((T.deligneCrossing b).hom.naturality (μIso (J) U V).hom).symm
    change (T.deligneCrossing b).hom.app _ ≫ _ ▷ X = X ◁ _ ≫ _ at nat
    rw [nat]
    simpa only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.app_hom, deligneCrossing_app, Category.assoc] using b.monoidal U V

omit [MonoidalCategory C] [MonoidalCategory D] [T.tensor.obj.Monoidal] in
/-- To check centrality of a morphism, test on exterior objects. -/
theorem comm_of_exterior {X Y : Center P} (f : X.1 ⟶ Y.1)
    (h : ∀ U : C × D, f ▷ (J).obj U ≫ (Y.2.β ((J).obj U)).hom =
      (X.2.β ((J).obj U)).hom ≫ (J).obj U ◁ f) (A : P) :
    f ▷ A ≫ (Y.2.β A).hom = (X.2.β A).hom ≫ A ◁ f := by
  let a (Z : Center P) : tensorLeft Z.1 ⟶ tensorRight Z.1 :=
    { app U := (Z.2.β U).hom
      naturality := fun _ _ g ↦ Z.2.naturality g }
  have e : (tensoringLeft P).map f ≫ a Y = a X ≫ (tensoringRight P).map f :=
    T.hom_ext (tensorLeft_rex k _) (tensorRight_rex k _) h
  exact NatTrans.congr_app e A

/-- The center of the Deligne product can be computed as the relative
center of the exterior product functor. -/
theorem centerRestriction_isEquivalence : (RelativeCenter.restrict (J)).IsEquivalence where
  faithful := ⟨fun h ↦ Center.ext _ _ (congrArg RelativeCenter.Hom.f h)⟩
  full := ⟨fun f ↦ ⟨⟨f.f, T.comm_of_exterior f.f f.comm⟩, RelativeCenter.Hom.ext rfl⟩⟩
  essSurj := ⟨fun Z ↦ ⟨⟨Z.1, T.extendHalfBraiding Z.2⟩, ⟨RelativeCenter.isoMk (Iso.refl _) fun U ↦ by
    change 𝟙 Z.1 ▷ (J).obj U ≫ (Z.2.β U).hom =
      (T.deligneCrossing Z.2).hom.app ((J).obj U) ≫ (J).obj U ◁ 𝟙 _
    simp⟩⟩⟩

/-- An explicit inverse to restriction. The underlying object and maps are
unchanged, so the exterior crossing formula holds on the nose. -/
def extendCenter : RelativeCenter (J) ⥤ Center P where
  obj Z := ⟨Z.1, T.extendHalfBraiding Z.2⟩
  map {Z W} f := ⟨f.f, T.comm_of_exterior
    (X := ⟨_, T.extendHalfBraiding Z.2⟩) (Y := ⟨_, T.extendHalfBraiding W.2⟩) f.f (fun U ↦ by
      change f.f ▷ (J).obj U ≫ (T.deligneCrossing W.2).hom.app _ =
        (T.deligneCrossing Z.2).hom.app _ ≫ (J).obj U ◁ f.f
      rw [deligneCrossing_app, deligneCrossing_app]
      exact f.comm U)⟩

/-- Extending and restricting recovers the original relative center object. -/
def extendCenterRestrict : T.extendCenter ⋙ RelativeCenter.restrict (J) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun Z ↦ RelativeCenter.isoMk (Iso.refl _) fun U ↦ by
    change 𝟙 Z.1 ▷ (J).obj U ≫ (Z.2.β U).hom =
      (T.deligneCrossing Z.2).hom.app ((J).obj U) ≫ (J).obj U ◁ 𝟙 _
    simp) (by
      intro Z W f
      exact RelativeCenter.Hom.ext ((Category.comp_id f.f).trans (Category.id_comp f.f).symm))

instance : T.extendCenter.IsEquivalence := by
  let := T.centerRestriction_isEquivalence
  let : (T.extendCenter ⋙ RelativeCenter.restrict (J)).IsEquivalence :=
    Functor.isEquivalence_of_iso T.extendCenterRestrict.symm
  exact Functor.isEquivalence_of_comp_right T.extendCenter (RelativeCenter.restrict (J))

end CatLib.DeligneTensorProduct
