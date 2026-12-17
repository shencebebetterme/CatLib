/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:47:11 +08:00
-/
module

public import CatLib.TensorCategory.Center.RegularSectionCrossing
public import CatLib.TensorCategory.Module.DualCenterAction

/-! # Restriction of central translation to the two regular actions

Transporting the crossing of an exterior central object through the regular
enveloping action gives precisely the crossing of the two sandwich functors.
The left and right identifications therefore assemble into isomorphisms
of bimodule functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.RegularEnvelopingAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
open SandwichLineator
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {k : Type*} [Field k]
    {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {E : Type u} [Category.{v} E] [MultitensorCategory k E] [MonoidalLeftAction E C]
    (T : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (r : RegularEnvelopingAction T.tensor.obj)

local notation "J" => T.tensor.obj
local notation "A" => C × Cᴹᵒᵖ
local notation "ZC" => Center C × Center Cᴹᵒᵖ
local notation "W" => BimoduleFunctor.regularCenter C

omit [MonoidalLeftAction E C] in
/-- Move the inverse half-braiding past the tensorator. -/
theorem crossing_inv (P : ZC) (Q : A) :
    ((T.centerExterior.obj P).2.β ((J).obj Q)).inv ≫ (μIso (J) (underlying P) Q).hom =
      (μIso (J) Q (underlying P)).hom ≫
        (J).map ((P.1.2.β Q.1).inv ×ₘ (P.2.2.β Q.2).inv) := by
  rw [Iso.inv_comp_eq, T.centerExterior_crossing]
  simp only [underlying, μIso_hom, Category.assoc, δ_μ_assoc, ← Functor.map_comp]
  simp
  rw [show (𝟙 (P.1.1 ⊗ Q.1) ×ₘ 𝟙 (P.2.1 ⊗ Q.2)) = 𝟙 _ from rfl, (J).map_id,
    Category.comp_id]

/-- The simultaneous action formula for the central translation. -/
theorem translation_crossing (P : ZC) (Q : A) (m : C) :
    μₗ (ModuleFunctor.centralTranslation (T.centerExterior.obj P)).toFunctor ((J).obj Q) m ≫
      (J).obj (underlying P) ⊴ₗ (r.iso Q m).hom ≫
        (r.iso (underlying P) (sandwich Q m)).hom =
    (J).obj Q ⊴ₗ (r.iso (underlying P) m).hom ≫
      (r.iso Q (sandwich (underlying P) m)).hom ≫ (pureCross P Q m).hom := by
  let U := underlying P
  change (((αₗ ((J).obj Q) ((J).obj U) m).inv ≫
    (((T.centerExterior.obj P).2.β ((J).obj Q)).inv ⊵ₗ m)) ≫
      (αₗ ((J).obj U) ((J).obj Q) m).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, r.assoc U Q m, ← comp_actionHomLeft_assoc,
    crossing_inv, comp_actionHomLeft, Iso.inv_comp_eq]
  simp only [pureCross, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, whiskerRightIso_hom]
  erw [Category.assoc, r.natural_pair_assoc, reassoc_of% r.assoc Q U m, Iso.hom_inv_id_assoc]
  rfl

local notation "V" P => ModuleFunctor.centralTranslation (M := C) (T.centerExterior.obj P)

/-- The component square after both arguments have been written as sandwiches. -/
theorem translation_restrict (P : ZC) (Q : A) (m : C) :
    ((r.restrict (V P)).iso Q m).hom ≫ (r.iso (underlying P) (sandwich Q m)).hom =
      (Q.1 ◁ (r.iso (underlying P) m).hom) ▷ Q.2.unmop ≫ (pureCross P Q m).hom := by
  apply (cancel_epi (r.iso Q ((V P).toFunctor.obj m)).hom).mp
  erw [← r.restrict_comm_assoc, translation_crossing T r P Q m, reassoc_of% r.natural_obj]
  rfl

section
variable {P : Center C × Center Cᴹᵒᵖ} {Z : Center C}
    (a : ∀ m, sandwich (underlying P) m ≅ m ⊗ Z.1)
    (nat : ∀ {m n : C} (f : m ⟶ n),
      ((underlying P).1 ◁ f) ▷ (underlying P).2.unmop ≫ (a n).hom = (a m).hom ≫ f ▷ Z.1)
    (compat : Compatible P Z a)

/-- Underlying identification of the two translation functors. -/
def translationIso : (V P).toFunctor ≅ tensorRight Z.1 :=
  NatIso.ofComponents (fun m => r.iso (underlying P) m ≪≫ a m) (by
    intro m n f
    change (J).obj (underlying P) ⊴ₗ f ≫ (r.iso _ n).hom ≫ (a n).hom =
      ((r.iso _ m).hom ≫ (a m).hom) ≫ f ▷ Z.1
    rw [reassoc_of% r.natural_obj, nat, Category.assoc])

include compat in
theorem translationIso_comm (Q : A) (m : C) :
    ((r.restrict (V P)).iso Q m).hom ≫ (translationIso T r a nat).hom.app (sandwich Q m) =
      (Q.1 ◁ (translationIso T r a nat).hom.app m) ▷ Q.2.unmop ≫
        ((ofBimodule ((W).obj Z).unmop).iso Q m).hom := by
  simp only [translationIso, NatIso.ofComponents_hom_app, Iso.trans_hom]
  erw [reassoc_of% translation_restrict T r P Q m, compat Q m, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]

include compat in
theorem translationIso_adapt (Q : A) (L : C ⥤ C)
    (b : ∀ m, sandwich Q m ≅ L.obj m)
    (nb : ∀ {m n} (g : m ⟶ n),
      (Q.1 ◁ g) ▷ Q.2.unmop ≫ (b n).hom = (b m).hom ≫ L.map g) (m : C) :
    ((r.restrict (V P)).adapt Q b m).hom ≫ (translationIso T r a nat).hom.app (L.obj m) =
      L.map ((translationIso T r a nat).hom.app m) ≫
        ((ofBimodule ((W).obj Z).unmop).adapt Q b m).hom := by
  apply (cancel_epi (b _).hom).mp
  erw [adapt_comm_assoc, (translationIso T r a nat).hom.naturality,
    reassoc_of% translationIso_comm T r a nat compat, ← reassoc_of% nb, adapt_comm]

/-- The resulting isomorphism respects both lineators. -/
def translationBimoduleIso (h : Compatible P Z a) :
    r.split (V P) ≅ ((W).obj Z).unmop := by
  refine BimoduleFunctor.isoMk (translationIso T r a nat) ?_ ?_
  · intro X m
    have e := translationIso_adapt T r a nat h (lPair X) (tensorLeft X) (lIso X) (l_nat X) m
    rw [show ((ofBimodule ((W).obj Z).unmop).adapt _ (lIso X) m).hom = _
      from ofBimodule_l _ X m] at e
    exact e
  · intro Y m
    have e := translationIso_adapt T r a nat h (rPair Y.unmop) (tensorRight Y.unmop)
      (rIso Y.unmop) (r_nat Y.unmop) m
    rw [show ((ofBimodule ((W).obj Z).unmop).adapt _ (rIso Y.unmop) m).hom = _
      from ofBimodule_r _ Y.unmop m] at e
    exact e

end

/-- For the first factor the component uses the original half-braiding. -/
def leftBimoduleIso (Z : Center C) : r.split (V (leftCenter Z)) ≅ ((W).obj Z).unmop :=
  translationBimoduleIso T r (leftTranslation Z) (fun {m n} f => by
    change (Z.1 ◁ f) ▷ (𝟙_ C) ≫ (ρ_ _).hom ≫ (Z.2.β n).hom =
      ((ρ_ _).hom ≫ (Z.2.β m).hom) ≫ f ▷ Z.1
    rw [rightUnitor_naturality_assoc, Z.2.naturality, Category.assoc]) (left_compatible Z)

/-- For the second factor it is enough to remove the tensor unit on the left. -/
def rightBimoduleIso (Z : Center C) : r.split (V (rightCenter Z)) ≅ ((W).obj Z).unmop :=
  translationBimoduleIso T r (rightTranslation Z) (r_nat Z.1) (right_compatible Z)

end CatLib.InternalHochschild.RegularEnvelopingAction
