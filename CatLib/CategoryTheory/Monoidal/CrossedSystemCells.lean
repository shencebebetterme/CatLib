/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:45:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemImage
public import CatLib.CategoryTheory.Monoidal.TensorCoefficient
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Recovering components of a transformation from homogeneous pairs -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.Image
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
open FactorTrees FactorImage
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {G C D : Type*} [Group G] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  {P : CrossedSystem G C} {J : C ⥤ D} [J.Monoidal]
  {K : C ⥤ D} [K.Monoidal] {g h m : G}
  {A : P.Image J} {B : P.Image K}
open TensorCoefficient
set_option backward.isDefEq.respectTransparency false

theorem eval_split (A : P.Image J) (p : g*h = m) (X Y : C) :
    (A.evalIso p X Y).hom = (split J X ((P.R g h).obj Y) (A.line m)).hom ≫
      J.obj X ◁ (A.lineEval p Y).hom ≫ (α_ _ _ _).inv := by
  simp only [evalIso,pair_hom,nest,FactorTrees.append,split,Iso.trans_hom,Iso.refl_hom,
    Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc,id_whiskerRight,comp_id]
  rfl

/-- The equations for a monoidal isomorphism on pairs, before reducing to generators. -/
structure OnPairs (A : P.Image J) (B : P.Image K) where
  obj (g : G) (X : C) : J.obj X ⊗ A.line g ≅ K.obj X ⊗ B.line g
  natural (g : G) {X Y : C} (f : X ⟶ Y) :
    J.map f ▷ A.line g ≫ (obj g Y).hom = (obj g X).hom ≫ K.map f ▷ B.line g
  tensor {g h m : G} (p : g*h = m) (X Y : C) :
    (obj m (P.mul g h X Y)).hom ≫ (B.evalIso p X Y).hom =
      (A.evalIso p X Y).hom ≫ ((obj g X).hom ⊗ₘ (obj h Y).hom)

namespace OnPairs
variable (a : OnPairs A B)

def line (g : G) : A.line g ≅ B.line g :=
  (strip J _).symm ≪≫ a.obj g (𝟙_ C) ≪≫ strip K _

def coeff (g : G) (X : C) : J.obj X ≅ K.obj X := by
  let := (A.inv g).isEquivalence_tensorRight
  exact (tensorRight (A.line g)).preimageIso (a.obj g X ≪≫ whiskerLeftIso _ (a.line g).symm)

theorem coeff_spec (g : G) (X : C) :
    (a.coeff g X).hom ▷ A.line g = (a.obj g X).hom ≫ K.obj X ◁ (a.line g).inv := by
  let := (A.inv g).isEquivalence_tensorRight
  exact (tensorRight (A.line g)).map_preimage _

theorem factor (g : G) (X : C) :
    (a.obj g X).hom = (a.coeff g X).hom ⊗ₘ (a.line g).hom := by
  rw [tensorHom_def,coeff_spec,assoc,← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,comp_id]

def base (g : G) : J ≅ K := NatIso.ofComponents (a.coeff g) (by
  intro X Y f
  let := (A.inv g).isEquivalence_tensorRight
  apply (tensorRight (A.line g)).map_injective
  change (J.map f ≫ (a.coeff g Y).hom) ▷ _ = ((a.coeff g X).hom ≫ K.map f) ▷ _
  rw [comp_whiskerRight,comp_whiskerRight,coeff_spec,coeff_spec,assoc,whisker_exchange,
    ← assoc,a.natural,assoc])

theorem coeff_unit (g : G) : (a.coeff g (𝟙_ C)).hom ≫ η K = η J := by
  let := (A.inv g).isEquivalence_tensorRight
  have t : (a.obj g (𝟙_ C)).hom ≫ (strip K _).hom = (strip J _).hom ≫ (a.line g).hom := by
    simp [line]
  have e := (tensor_strip (f := η J ≫ Functor.LaxMonoidal.ε K) (by simp)).mp t
  rw [a.factor,tensorHom_def,tensorHom_def,cancel_mono] at e
  have h : (a.coeff g (𝟙_ C)).hom = η J ≫ Functor.LaxMonoidal.ε K :=
    (tensorRight (A.line g)).map_injective e
  simp [h]

theorem expanded (p : g*h = m) (X Y : C) :
    (a.obj m (P.mul g h X Y)).hom ≫ (split K X ((P.R g h).obj Y) (B.line m)).hom ≫
        K.obj X ◁ (B.lineEval p Y).hom =
      (split J X ((P.R g h).obj Y) (A.line m)).hom ≫
        ((a.coeff g X).hom ⊗ₘ ((A.lineEval p Y).hom ≫ ((a.line g).hom ⊗ₘ (a.obj h Y).hom))) := by
  have e := a.tensor p X Y
  rw [eval_split,eval_split,a.factor g X] at e
  simp only [assoc,← associator_inv_naturality] at e
  rw [← assoc,← assoc,← assoc (split J _ _ _).hom,← assoc,cancel_mono] at e
  simpa only [assoc,← id_tensorHom,tensorHom_comp_tensorHom,id_comp] using e

theorem line_square (p : g*h = m) (Y : C) :
    (a.obj m ((P.R g h).obj Y)).hom ≫ (B.lineEval p Y).hom =
      (A.lineEval p Y).hom ≫ ((a.line g).hom ⊗ₘ (a.obj h Y).hom) := by
  have e := congrArg (· ≫ (strip K (B.line g ⊗ (K.obj Y ⊗ B.line h))).hom)
    (a.expanded p (𝟙_ C) Y)
  simp only [assoc,strip_square (a.coeff_unit g)] at e
  have r := strip_square (J := K) (K := K) (a := 𝟙 _) (by simp) (B.lineEval p Y).hom
  rw [id_tensorHom] at r
  rw [r,split_left_assoc,split_left_assoc,← assoc,← a.natural,assoc] at e
  exact (cancel_epi (J.map (λ_ ((P.R g h).obj Y)).hom ▷ A.line m)).mp e


theorem split_image (p : g*h = m) (X Y : C) :
    (a.coeff m (X ⊗ (P.R g h).obj Y)).hom ≫ δ K _ _ =
      δ J X ((P.R g h).obj Y) ≫ ((a.coeff g X).hom ⊗ₘ (a.coeff m ((P.R g h).obj Y)).hom) := by
  let := (A.inv m).isEquivalence_tensorRight
  apply (split_tensor (a.line m).hom).mp
  have t := a.expanded p X Y
  rw [← a.line_square] at t
  rw [← a.factor,← a.factor]
  apply (cancel_mono (K.obj X ◁ (B.lineEval p Y).hom)).mp
  rw [assoc,t,assoc,← id_tensorHom,tensorHom_comp_tensorHom,comp_id]

theorem components (g m : G) (X Y : C) :
    (a.coeff m (X ⊗ Y)).hom ≫ δ K _ _ =
      δ J X Y ≫ ((a.coeff g X).hom ⊗ₘ (a.coeff m Y).hom) := by
  let h := g⁻¹*m
  let := P.equiv g
  let := (P.inv g h).isEquivalence_tensorRight
  let : (P.R g h).IsEquivalence :=
    inferInstanceAs (P.twist g ⋙ tensorRight (P.factor g h)).IsEquivalence
  let Z := (P.R g h).objPreimage Y
  let f : (P.R g h).obj Z ≅ Y := (P.R g h).objObjPreimageIso Y
  have nat {X Y : C} (t : X ⟶ Y) :
      J.map t ≫ (a.coeff m Y).hom = (a.coeff m X).hom ≫ K.map t :=
    (a.base m).hom.naturality t
  apply (cancel_epi (J.map (X ◁ f.hom))).mp
  rw [← assoc,nat,assoc,← δ_natural_right,← assoc,a.split_image (mul_inv_cancel_left g m) X Z,
    assoc,← δ_natural_right_assoc,← id_tensorHom,← id_tensorHom,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,id_comp,comp_id,nat]

theorem coeff_eq (g m : G) (X : C) : (a.coeff g X).hom = (a.coeff m X).hom := by
  have t := (a.components g m X (𝟙_ C)).symm.trans (a.components m m X (𝟙_ C))
  rw [cancel_epi,tensorHom_def,tensorHom_def,cancel_mono] at t
  let := (isTensorInvertible_unit.map J).isEquivalence_tensorRight
  exact (tensorRight (J.obj (𝟙_ C))).map_injective t

instance (g : G) : (a.base g).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  apply (cancel_mono (δ K X Y)).mp
  change (Functor.LaxMonoidal.μ J X Y ≫ (a.coeff g (X ⊗ Y)).hom) ≫ _ = _
  rw [assoc,a.components g g,assoc,Functor.Monoidal.μ_δ,
    Functor.Monoidal.μ_δ_assoc,comp_id]
  rfl

theorem formula (g : G) (X : C) :
    (a.obj g X).hom = (a.base 1).hom.app X ⊗ₘ (a.line g).hom := by
  rw [a.factor,a.coeff_eq g 1]
  rfl

end OnPairs

end CatLib.CrossedSystem.Image
