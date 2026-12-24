/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:27:07 +08:00
-/
import papers.P1967_Benabou_IntroductionToBicategories.Main
import papers.P1974_Kelly_Street_ElementsOf2Categories.Main
import papers.P1998_Leinster_BasicBicategories.Main
import papers.P2004_Elgueta_Coordinatized2Vect.Main
import papers.P2014_Chen_SeparableFunctorsAndMonads.Main
import papers.P2019_Gaiotto_JohnsonFreyd_Condensations.Main
import papers.P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums.Main
import papers.P20201231_Decoppet_MultifusionCategories.Main
import papers.P2006_Joyal_Kock_WeakUnits.Main
import papers.P2007_Cheng_Gurski_DegenerateTricategories.Main

/-! # Clients of the higher category reader -/

open CategoryTheory CatLib CatLib.TwoCategory
universe w v u

section
open Bicategory Opposite
variable {B : Type u} [Bicategory.{w,v} B] {F : Bᵒᵖ ⥤ᵖ Cat.{w,v}}
    {P Q X : B} {x : F.obj (op P)} {y : F.obj (op Q)}

example (hx : Biuniversal F x) (hy : Biuniversal F y) :
    Nonempty (Bicategory.Equivalence P Q) := ⟨hx.unique hy⟩

example (hx : Biuniversal F x) (z : F.obj (op X)) :
    ∃ f : X ⟶ P, Nonempty ((F.map f.op).toFunctor.obj x ≅ z) :=
  ⟨hx.lift z, ⟨hx.comparison z⟩⟩

example (hx : Biuniversal F x) {f g : X ⟶ P}
    (u : (F.map f.op).toFunctor.obj x ⟶ (F.map g.op).toFunctor.obj x) :
    ∃! a : f ⟶ g, (F.map₂ (Bicategory.Opposite.op2 a)).toNatTrans.app x = u :=
  hx.uniqueCell u
end

section
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {k : Type*} [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    {G : Gray.MonoidStructure B}

example (h : Gray.IsMultifusion k G) :
    letI := h.finite
    letI := endRigid G.unit
    IsMultifusionCategory k (EndMonoidal G.unit) := h.omega

example [IsAlgClosed k] (h : Gray.IsFusion k G) :
    letI := h.finite
    letI := endRigid G.unit
    IsFusionCategory k (EndMonoidal G.unit) := by
  let := h.finite
  exact h.omega.1

example [IsAlgClosed k] (h : Gray.IsFusion k G) (f g : EndMonoidal G.unit) :
    letI := G.braided
    BraidedCategory.braiding f g = G.unitTensor.crossing f g := h.omega.2 f g

example (h : Gray.IsFusion k G) (c : Connected B) : Generates G.unit :=
  h.unit_generates c
end

section
variable {k : Type u} [Field k] [IsAlgClosed k] (A : TwoVect.{u,u+1} k)
open TwoVect

example {m n : ℕ} (hm : DirectSum (fun _ : Fin m => vect k) A)
    (hn : DirectSum (fun _ : Fin n => vect k) A) : m = n :=
  ((copies_vect_iff A m).mp ⟨hm⟩).symm.trans ((copies_vect_iff A n).mp ⟨hn⟩)

example {n : ℕ} (d : DirectSum (fun _ : Fin (n+1) => vect k) A) : Generates A := by
  rw [generates_iff_rank_pos, (copies_vect_iff A _).mp ⟨d⟩]
  exact Nat.succ_pos _
end

example (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [MultifusionCategory k C] (M N : ModCat.{v,u} k C)
    (c : Condensation M N) : Nonempty (Condensation (ModCat.regular k C) N) := by
  obtain ⟨s⟩ := ModCat.regular_condenses k C M
  exact ⟨s.comp c⟩

#print axioms MonoidalSingleObj.endMonoidalStarFunctorEquivalence
#print axioms singlePairing
#print axioms single_hasAdjoints_iff
#print axioms singleLocallyFinite
#print axioms Bicategory.mateEquiv_hcomp
#print axioms Bicategory.mateEquiv_vcomp
#print axioms rightAdjointIso_trans
#print axioms horizontal_comp
#print axioms mateLinearEquiv
#print axioms Yoneda.equivalence
#print axioms Yoneda.locallyEquivalent
#print axioms Biuniversal.uniqueCell
#print axioms Biuniversal.unique
#print axioms strictPseudofunctors
#print axioms strictification_strict
#print axioms strictification
#print axioms TwoVect.components
#print axioms TwoVect.matrixEquivalence
#print axioms TwoVect.rank_hom
#print axioms TwoVect.equivalent_iff_rank_eq
#print axioms TwoVect.copies_vect_iff
#print axioms TwoVect.decomposition
#print axioms TwoVect.tensorHomEquivalence
#print axioms MonadSeparation.counitSection_counit
#print axioms MonadSeparation.algebraSplitting
#print axioms SeparableMonad.splittingInCat
#print axioms SeparableMonad.separable_iff_splits_in_cat
#print axioms FunctorSeparation
#print axioms FunctorSeparation.iff_counit
#print axioms FunctorSeparation.iff_retract
#print axioms FunctorSeparation.monad
#print axioms FunctorSeparation.iff_forget
#print axioms bijective_on_retracts
#print axioms karoubiEquivalence_iff
#print axioms equivalence_iff_karoubi
#print axioms FunctorSeparation.iff_comparison
#print axioms FunctorSeparation.iff_monadic
#print axioms EquivariantObject.strict_comparison
#print axioms EquivariantObject.OrbitCoproduct.strictly_monadic
#print axioms EquivariantObject.average_order
#print axioms EquivariantObject.separable_orbit
#print axioms coassoc_of_frobenius
#print axioms Condensation.comp
#print axioms Condensation.toCondensationMonad
#print axioms Condensation.splitting
#print axioms IsCondensationComplete.separable_iff_splits
#print axioms end_isMultifusion
#print axioms simple_iff_end_fusion
#print axioms comp_ne_zero
#print axioms componentSetoid
#print axioms Gray.IsMultifusion.omega
#print axioms Gray.IsFusion.omega
#print axioms Gray.IsFusion.unit_generates
#print axioms Gray.IsFusion.stronglyFusion_iff_rank_one
#print axioms Gray.IsStronglyFusion.omegaEquivalenceSmall
#print axioms Comparison.exists_reconstruction
#print axioms Gray.IsFusion.reconstruction
#print axioms DirectSum.condensation
#print axioms exists_multifusion_generator
#print axioms simple_generates
#print axioms TwoVect.generates_iff_rank_pos
#print axioms ModCat.regularEnd
#print axioms ModCat.locallyFiniteSemisimple
#print axioms ModCat.exists_algebra_presentation
#print axioms ModCat.regular_condenses
#print axioms ModCat.regular_generates
#print axioms ModCat.connected
#print axioms ModCat.condensationEmbedding
#print axioms ModCat.orbitIso
#print axioms Comparison.locallyEquivalent
#print axioms Comparison.reconstruction
#print axioms Gray.UnitTensor.braided
#print axioms Gray.UnitTensor.braiding_eq
#print axioms Gray.MonoidStructure.braided
#print axioms Gray.Braided.unitTensor
#print axioms Gray.Braided.coherent
#print axioms Gray.Braided.crossing_eq
#print axioms Gray.Braided.comparisonBraided
