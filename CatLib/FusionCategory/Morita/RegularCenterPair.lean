/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:27:55 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleCentralComparison
public import CatLib.TensorCategory.Center.RegularCentralSections
public import CatLib.TensorCategory.Module.RegularCentralComparison

/-! # Central actions for the regular bimodule

Evaluation of regular bimodule endofunctors at the unit is the inverse
of right translation by a central object. On the two central factors this
gives the negative and positive sections of the double center, respectively.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal FusionCenter
open InternalHochschild.RegularEnvelopingAction
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
variable (k : Type*) [Field k] (C : Type*) [Category* C] [MultifusionCategory k C]
local notation "Reg" => regular k C
local notation "W" => BimoduleFunctor.regularCenter C
local notation "H" => mapEquivalence (W)
local notation "χ" => CentralTranslationComparison.regular C
local notation "L" => reverseBraided (A := Center C)
local notation "R" => Center.ofBraided (Center C)

/-- The half-braiding identifies left and right translation as bimodule functors. -/
def regularLeftIso (Z : Center C) :
    ((Reg).centerLeft.obj Z).1.unmop ≅ ((W).obj Z).unmop := by
  let i : tensorLeft Z.1 ≅ tensorRight Z.1 :=
    NatIso.ofComponents (Z.2.β) (fun f => Z.2.naturality f)
  refine BimoduleFunctor.isoMk i ?_ ?_
  · intro X m
    change C at m
    change (centralActionIso Z X m).inv ≫ ((χ).iso Z (X ⊙ₗ m)).hom =
      X ⊴ₗ ((χ).iso Z m).hom ≫ μₗ (MonoidalRightAction.actionRight C Z.1) X m
    erw [(χ).left, Iso.inv_hom_id_assoc]
    rfl
  intro Y m
  change C at m
  change Functor.OplaxLeftLinear.δₗ (MonoidalRightAction.actionRight C Y.unmop) Z.1 m ≫
      ((χ).iso Z (Y ⊙ₗ m)).hom =
    Y ⊴ₗ ((χ).iso Z m).hom ≫ (centralActionIso ((CenterOpposite.functor C).obj Z) Y m).inv
  apply (cancel_epi (μₗ (MonoidalRightAction.actionRight C Y.unmop) Z.1 m)).mp
  apply (cancel_mono (centralActionIso ((CenterOpposite.functor C).obj Z) Y m).hom).mp
  simp only [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact (χ).right Z Y m

/-- The left action agrees with the negative central section. -/
def regularLeftSectionIso (Z : Center C) :
    (Reg).centerLeft.obj Z ≅ (H).obj ((L).obj Z) := by
  let i := (regularLeftIso k C Z).mop
  refine Center.isoMk ⟨i.hom, RelativeCenter.comm_of_image (W)
    (X := (Reg).centerLeft.obj Z) (Y := (H).obj ((L).obj Z)) _ ?_⟩
  intro X
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  change C at m
  change (Z.2.β (m ⊗ X.1)).hom ≫
      (((H).obj ((L).obj Z)).2.β ((W).obj X)).hom.unmop.hom.app m =
    (((Reg).centerLeft.obj Z).2.β ((W).obj X)).hom.unmop.hom.app m ≫ (Z.2.β m).hom ▷ X.1
  rw [transport_negative]
  erw [centerLeft_crossing]
  change _ = (α_ Z.1 m X.1).inv ≫ (Z.2.β m).hom ▷ X.1
  rw [Z.2.monoidal]
  simp

/-- The right action agrees with the positive central section. -/
def regularRightSectionIso (Z : Center C) :
    (Reg).centerRight.obj Z ≅ (H).obj ((R).obj Z) := by
  refine Center.isoMk ⟨𝟙 _, RelativeCenter.comm_of_image (W)
    (X := (Reg).centerRight.obj Z) (Y := (H).obj ((R).obj Z)) _ ?_⟩
  intro X
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  change C at m
  erw [transport_positive, centerRightMop_crossing]
  rfl

/-- The negative section is the left action, naturally in the translating object. -/
def regularLeftSection : (Reg).centerLeft ≅ (L) ⋙ (H) :=
  NatIso.ofComponents (regularLeftSectionIso k C) (by
    intro Z X f
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    exact f.comm m)

/-- The positive section is the right action, naturally in the translating object. -/
def regularRightSection : (Reg).centerRight ≅ (R) ⋙ (H) :=
  NatIso.ofComponents (regularRightSectionIso k C) (by
    intro Z X f
    apply Center.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

private theorem negativeTensor (Z X : Center C) :
    (μ ((L) ⋙ (H)) Z X).f = μ (W) Z X := by
  change (𝟙 _ ≫ μ (W) Z X) ≫ (W).map (𝟙 _) = _
  rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem positiveTensor (Z X : Center C) :
    (μ ((R) ⋙ (H)) Z X).f = μ (W) Z X := by
  change (𝟙 _ ≫ μ (W) Z X) ≫ (W).map (𝟙 _) = _
  rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

instance : (regularLeftSection k C).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro Z X
  apply Center.ext
  change (μ (Reg).centerLeft Z X).f ≫ _ = _ ≫ (μ ((L) ⋙ (H)) Z X).f
  erw [centerLeft_tensor, negativeTensor]
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  change C at m
  change (μ (Reg).centralEndofunctor Z X).unmop.hom.app m ≫ ((χ).iso (Z ⊗ X) m).hom =
    (Z.1 ◁ ((χ).iso X m).hom ≫ ((χ).iso Z (m ⊗ X.1)).hom) ≫ (μ (W) Z X).unmop.hom.app m
  erw [centralEndofunctor_tensor, BimoduleFunctor.regularCenter_tensorator, Category.assoc,
    ← CenterOpposite.μ_unmop Z X]
  exact (χ).tensor Z X m

instance : (regularRightSection k C).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro Z X
  apply Center.ext
  change (μ (Reg).centerRight Z X).f ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (μ ((R) ⋙ (H)) Z X).f
  erw [Category.comp_id, id_tensorHom_id, Category.id_comp, positiveTensor]
  let J := CenterOpposite.functor C
  change (μ (Reg).centerRightMop (J.obj Z) (J.obj X)).f ≫
      (Reg).rightCentralEndofunctor.map (μ J Z X) = _
  rw [centerRightMop_tensor]
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  change C at m
  change (μ (Reg).rightCentralEndofunctor (J.obj Z) (J.obj X)).unmop.hom.app m ≫
    m ◁ (μ J Z X).f.unmop = (μ (W) Z X).unmop.hom.app m
  erw [rightCentralEndofunctor_tensor, BimoduleFunctor.regularCenter_tensorator,
    ← CenterOpposite.μ_unmop Z X]
  rfl

/-- The central bimodule of the regular category is the identity, with
its two sections in the order prescribed by functional composition. -/
theorem regular_centerPair :
    MonoidallyIsomorphic (Reg).centerPair (((L).prod (R) ⋙ tensor (Center (Center C))) ⋙ (H)) :=
  MonoidallyIsomorphic.comparePairs (F := L) (G := R)
    (F' := (Reg).centerLeft) (G' := (Reg).centerRight) (H)
    ⟨regularLeftSection k C, inferInstance⟩ ⟨regularRightSection k C, inferInstance⟩

end CatLib.FiniteSemisimpleBimoduleCategory
