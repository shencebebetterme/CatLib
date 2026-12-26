/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:04:37 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.GammaIso

/-! # Products of extensions in the double-module comparison
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "Ind" => inductionFunctor k H
local notation "G" => (V) ⋙ (Ind)
local notation "a" => inductionAdjunction k H
local notation "R" => CatLib.Bar.term (G)
local notation "D₀" => CategoryTheory.Functor.obj (F)
variable (X W : RelativeCenter (𝟭 (FiniteModuleRep k H)))
local notation "P" => fun A => doubleResolution k H (D₀ A)
local notation "CY" => fun A B n => Augmented.cocycles (P A) k (D₀ B) n
local notation "Ext" => fun A B n => CatLib.Bar.relativeExt (a) (D₀ A) k (D₀ B) n
local notation "Coh" => fun A B n => HomologicalComplex.homology (Bar.complex k (T) A B) n
variable (n : ℕ)

attribute [local instance] CatLib.Bar.comonadAdditive

variable (B : RelativeCenter (𝟭 (FiniteModuleRep k H))) (m : ℕ)

theorem gammaCycle_product (g : CY X W m) (f : CY W B n) :
    (gammaCycle k H X B (m+n)).symm
        ((CatLib.Bar.yonedaLift (a).toComonad m g.val g.property).product k f) =
      Bar.productCycle k (T) X W B m n
        ((gammaCycle k H X W m).symm g) ((gammaCycle k H W B n).symm f) := by
  apply (gammaCycle k H X B (m+n)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change CatLib.Bar.liftMap (a).toComonad m g.val n ≫ f.val = gamma k H X B (m+n)
    (Bar.productCycle k (T) X W B m n _ _).val
  rw [← Bar.cochainProduct_cycle, gamma_product]
  change _ = CatLib.Bar.liftMap (a).toComonad m
    (gamma k H X W m ((gamma k H X W m).symm g.val)) n ≫
    gamma k H W B n ((gamma k H W B n).symm f.val)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Transport splicing along the explicit cochain formula (71). -/
theorem gammaClass_yoneda (x : Ext X W m) (y : Ext W B n) :
    gammaClass k H X B (m+n) (Augmented.yoneda k (double_resolves k H (D₀ X))
        (double_resolves k H (D₀ W)) x y) =
      Bar.yoneda k (T) X W B m n (gammaClass k H X W m x) (gammaClass k H W B n y) := by
  obtain ⟨g, rfl⟩ := (P X).classOf_surjective k (D₀ W) m x
  obtain ⟨f, rfl⟩ := (P W).classOf_surjective k (D₀ B) n y
  refine Eq.trans (congrArg (gammaClass k H X B (m+n))
    (Augmented.yoneda_classOf k (double_resolves k H (D₀ X)) (double_resolves k H (D₀ W))
    g f (CatLib.Bar.yonedaLift (a).toComonad m g.val g.property))) ?_
  rw [gammaClass_classOf, gammaClass_classOf, gammaClass_classOf, Bar.yoneda_classOf,
    gammaCycle_product]

end CatLib.DavydovYetter.Hopf
