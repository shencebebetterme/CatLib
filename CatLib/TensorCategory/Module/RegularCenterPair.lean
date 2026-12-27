/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteBimoduleIntertwiner
public import CatLib.TensorCategory.Center.RegularPair
public import CatLib.TensorCategory.Module.RegularBimoduleCenter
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
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal FusionCenter

open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteMultitensorCategory k C]
local notation "Reg" => regular k C
local notation "W" => BimoduleFunctor.regularCenter C
local notation "K" => centerRight (regular k C) ⋙ Center.forget (endCat (regular k C))
local notation "χ" => CentralTranslationComparison.regular C
local notation "L" => reverseBraided (A := Center C)
local notation "R" => Center.ofBraided (Center C)

/-- The half-braiding identifies left and right translation as bimodule functors. -/
def regularLeftIso (Z : Center C) :
    ((Reg).centralEndofunctor.obj Z).unmop ≅ ((W).obj Z).unmop := by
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

/-- Forgetting the half-braiding and retaining the underlying
bimodule functor recovers the usual regular center equivalence. -/
def regularRightIso : (K) ⋙ (Reg).endEmbedding ≅ W := Iso.refl _

instance regularRight_isEquivalence : (K).IsEquivalence where
  faithful := (regularRightIso k C).faithful_of_comp
  full := CategoryTheory.Functor.Full.of_comp_faithful_iso (regularRightIso k C)
  essSurj := ⟨fun Y => ⟨(W).objPreimage ((Reg).endEmbedding.obj Y),
    ⟨(Reg).endEmbedding.preimageIso ((W).objObjPreimageIso ((Reg).endEmbedding.obj Y))⟩⟩⟩

/-- Half-braiding as a natural isomorphism between the two actions. -/
def regularComparison : (Reg).centerLeft ⋙ Center.forget (Reg).endCat ≅ K :=
  NatIso.ofComponents
    (fun Z => (Reg).liftEndIso (regularLeftIso k C Z)) (by
      intro Z X f
      apply (Reg).endEmbedding.map_injective
      apply Quiver.Hom.unmop_inj
      apply BimoduleFunctor.Hom.ext
      ext m
      exact f.comm m)

instance : (regularComparison k C).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro Z X
  change (𝟙 _ ≫ (μ (Reg).centerLeft Z X).f) ≫ _ =
    _ ≫ 𝟙 _ ≫ (μ (Reg).centerRight Z X).f
  rw [Category.id_comp, Category.id_comp]
  apply (Reg).endEmbedding.map_injective
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  change C at m
  let J := CenterOpposite.functor C
  rw [MonoidalCategory.tensorHom_def']
  change (μ (Reg).centerLeft Z X).f.f.unmop.hom.hom.app m ≫ ((χ).iso (Z ⊗ X) m).hom =
    (Z.1 ◁ ((χ).iso X m).hom ≫ ((χ).iso Z (m ⊗ X.1)).hom) ≫
      (μ (Reg).centerRightMop (J.obj Z) (J.obj X)).f.f.unmop.hom.hom.app m ≫ m ◁ (μ J Z X).f.unmop
  erw [centerLeft_tensor, centerRightMop_tensor, Category.assoc]
  exact (χ).tensor Z X m

/-- The central bimodule of the regular category is the identity, with
its two sections in the order prescribed by functional composition. -/
theorem regular_centerPair :
    MonoidallyIsomorphic (Reg).centerPair
      (((L).prod (R) ⋙ tensor (Center (Center C))) ⋙ mapEquivalence (K)) :=
  regularPair (Reg).centerLeft (Reg).centerRight
    (regularComparison k C) (Reg).centerLeft_centralizes_right

end CatLib.FiniteBimoduleCategory
