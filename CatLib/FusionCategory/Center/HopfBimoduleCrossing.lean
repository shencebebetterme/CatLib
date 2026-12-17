/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:01:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimodule
public import CatLib.TensorCategory.Module.InternalHomComparison
public import CatLib.TensorCategory.Module.HochschildEnveloping

/-! # The two actions on the canonical Hopf bimodule (EGNO 9.2.4)

For a module endofunctor, two translates of the unit that give the same object
identify the corresponding translates of the value at the unit. For the
rank-one endofunctor this identification is the image of (7.55).
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom
open Functor.LeftLinear Functor.LaxLeftLinear
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C]

section
variable (F : ModuleFunctor E C C) {W : E} {Y : C}

/-- Evaluate a module endofunctor on a chosen translate of the unit. -/
def sectionComparison (a : W ⊙ₗ (𝟙_ C) ≅ Y) :
    W ⊙ₗ F.toFunctor.obj (𝟙_ C) ≅ F.toFunctor.obj Y :=
  μₗIso F.toFunctor W _ ≪≫ F.toFunctor.mapIso a

/-- A module transformation commutes with the comparison, including the
identification of the translated unit. -/
@[reassoc] theorem sectionComparison_natural {G : ModuleFunctor E C C} (t : F ⟶ G)
    (a : W ⊙ₗ (𝟙_ C) ≅ Y) :
    W ⊴ₗ t.hom.app (𝟙_ C) ≫ (sectionComparison G a).hom =
      (sectionComparison F a).hom ≫ t.hom.app Y := by
  change _ ≫ μₗ G.toFunctor W _ ≫ G.toFunctor.map a.hom =
    (μₗ F.toFunctor W _ ≫ F.toFunctor.map a.hom) ≫ _
  rw [← Category.assoc, ← t.comm, Category.assoc, ← t.hom.naturality, Category.assoc]

end

variable (J : C × C ⥤ E) (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)

/-- Comparison of left and right pure translations on a module functor.
The two isomorphisms at the unit are the canonical sections of EGNO 7.18.5. -/
def sectionCrossing (F : ModuleFunctor E C C) (Y : C) :
    J.obj (Y, 𝟙_ C) ⊙ₗ F.toFunctor.obj (𝟙_ C) ≅
      J.obj (𝟙_ C, Y) ⊙ₗ F.toFunctor.obj (𝟙_ C) :=
  sectionComparison F ((leftSection J e).app Y) ≪≫
    (sectionComparison F ((rightSection J e).app Y)).symm

/-- The two lineator squares combine to give the crossing square. In
particular this applies to the isomorphism of Remark 7.12.29. -/
@[reassoc] theorem sectionCrossing_natural {F G : ModuleFunctor E C C} (t : F ⟶ G) (Y : C) :
    J.obj (Y, 𝟙_ C) ⊴ₗ t.hom.app (𝟙_ C) ≫ (sectionCrossing J e G Y).hom =
      (sectionCrossing J e F Y).hom ≫ J.obj (𝟙_ C, Y) ⊴ₗ t.hom.app (𝟙_ C) := by
  let a := (rightSection J e).app Y
  apply (cancel_mono (sectionComparison G a).hom).1
  simp only [sectionCrossing, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [sectionComparison_natural F t a, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact sectionComparison_natural F t _

variable {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

/-- The module endofunctor `[1,-] ⊙ 1`. -/
def unitRankOne : ModuleFunctor E C C :=
  (moduleFunctor h).comp (actionRightModuleFunctor (𝟙_ C))

private theorem freeSectionIso_hom {S : C ⥤ E} (a : S ⋙ actionRight E (𝟙_ C) ≅ 𝟭 C) (Y : C) :
    ((freeSectionIso h S a).app Y).hom.f =
      (lineator h (S.obj Y) (𝟙_ C)).hom ≫ (functor h).map (a.app Y).hom := by
  change ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _) ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  simp
  rfl

private theorem sectionComparison_rankOne {S : C ⥤ E} (a : S ⋙ actionRight E (𝟙_ C) ≅ 𝟭 C)
    (Y : C) :
    (sectionComparison (unitRankOne h) (a.app Y)).hom =
      (αₗ (S.obj Y) (H (𝟙_ C)) (𝟙_ C)).inv ≫
        ((freeSectionIso h S a).app Y).hom.f ⊵ₗ (𝟙_ C) := by
  rw [freeSectionIso_hom, comp_actionHomLeft]
  change (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
  exact Category.assoc _ _ _

/-- Applying the orbit functor at the unit to the actual map (7.55)
gives the crossing of the rank-one module endofunctor. The two module
associators put the evaluated source and target in the same parentheses. -/
theorem sectionCrossing_eq_map_ρ (Y : C) :
    (sectionCrossing J e (unitRankOne h) Y).hom =
      (αₗ (J.obj (Y, 𝟙_ C)) (H (𝟙_ C)) (𝟙_ C)).inv ≫
        ((ρ h J e).app Y).hom.f ⊵ₗ (𝟙_ C) ≫
      (αₗ (J.obj (𝟙_ C, Y)) (H (𝟙_ C)) (𝟙_ C)).hom := by
  let a := (leftSection J e)
  let b := (rightSection J e)
  apply (cancel_mono (sectionComparison (unitRankOne h) (b.app Y)).hom).1
  change (_ ≫ (sectionComparison (unitRankOne h) (b.app Y)).inv) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sectionComparison_rankOne h a, sectionComparison_rankOne h b]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  congr 1
  rw [← comp_actionHomLeft]
  congr 1
  change _ = (((freeLeftIso h J e).app Y).hom.f ≫
      ((freeRightIso h J e).app Y).inv.f) ≫ ((freeRightIso h J e).app Y).hom.f
  rw [Category.assoc]
  have cancel := congrArg Monad.Algebra.Hom.f (((freeRightIso h J e).app Y).inv_hom_id)
  change _ ≫ _ = 𝟙 _ at cancel
  rw [cancel, Category.comp_id]
  rfl

section Regular

variable (P : C × Cᴹᵒᵖ ⥤ E) [P.Monoidal] (r : InternalHochschild.RegularEnvelopingAction P)

/-- Label the right factor by its underlying object in the original category. -/
abbrev exterior := (𝟭 C).prod (mopEquiv C).functor ⋙ P

/-- The regular enveloping action evaluated at the unit multiplies the factors. -/
def exteriorOrbit : exterior P ⋙ actionRight E (𝟙_ C) ≅ tensor C :=
  NatIso.ofComponents (fun p => r.orbit.app (p.1,mop p.2)) (by
    intro p q f
    exact r.orbit.hom.naturality (f.1 ×ₘ (mopEquiv C).functor.map f.2))

/-- Removing the right unit identifies the first pure translate with left tensoring. -/
def translateLeft (Y M : C) : P.obj (Y, mop (𝟙_ C)) ⊙ₗ M ≅ Y ⊗ M :=
  r.iso _ M ≪≫ ρ_ _

/-- Removing the left unit identifies the second pure translate with right tensoring. -/
def translateRight (Y M : C) : P.obj (𝟙_ C, mop Y) ⊙ₗ M ≅ M ⊗ Y :=
  r.iso _ M ≪≫ whiskerRightIso (λ_ M) Y

/-- The crossing on the actual tensor products in C. -/
def tensorCrossing (F : ModuleFunctor E C C) (Y : C) :
    Y ⊗ F.toFunctor.obj (𝟙_ C) ≅ F.toFunctor.obj (𝟙_ C) ⊗ Y :=
  (translateLeft P r Y _).symm ≪≫ sectionCrossing (exterior P) (exteriorOrbit P r) F Y ≪≫
    translateRight P r Y _

/-- In the regular action, the evaluated Hopf bimodule map acts on the object
`[1,1] ⊙ 1` by the left-to-right crossing of the rank-one module endofunctor. -/
theorem tensorCrossing_eq_map_ρ (Y : C) :
    (tensorCrossing P r (unitRankOne h) Y).hom =
      (translateLeft P r Y _).inv ≫
      (αₗ (P.obj (Y, mop (𝟙_ C))) (H (𝟙_ C)) (𝟙_ C)).inv ≫
      ((ρ h (exterior P) (exteriorOrbit P r)).app Y).hom.f ⊵ₗ (𝟙_ C) ≫
      (αₗ (P.obj (𝟙_ C,mop Y)) (H (𝟙_ C)) (𝟙_ C)).hom ≫
      (translateRight P r Y _).hom := by
  simp only [tensorCrossing, Iso.trans_hom, Iso.symm_hom, sectionCrossing_eq_map_ρ,
    Category.assoc]
  rfl

end Regular
end CatLib.HopfBimodule
