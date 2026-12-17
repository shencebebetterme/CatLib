/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:13:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MultidegreeQuotient
public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import Mathlib.Basic.Complex.Basic

/-! # Coinvariants for several attached disks

Tensoring the quotient maps still gives the universal quotient for
independent motions in each disk. The proof uses rigidity to move
one factor to the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits Semisimple ColoredBraid
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]


/-- The quotient and the family of motions for one disk or a tree of disks. -/
structure System (C : Type*) [Category* C] [FusionCategory ℂ C] where
  source : C
  target : C
  quotient : source ⟶ target
  epi : Epi quotient
  motions : Set (source ⟶ source)
  fixed : ∀ s ∈ motions, s ≫ quotient = quotient
  desc : ∀ {Z : C} (f : source ⟶ Z), (∀ s ∈ motions, s ≫ f = f) →
    ∃ g : target ⟶ Z, quotient ≫ g = f

attribute [instance] System.epi

def single [BraidedCategory C] {I : Type*} [Fintype I] (F : I → C)
    {n : ℕ} (w : Fin n → I) : System C where
  source := word F w
  target := piece F n (content w)
  quotient := wordQuotient F w
  epi := inferInstance
  motions := Set.range (coloredMove F w)
  fixed := by rintro _ ⟨g,rfl⟩; exact coloredMove_wordQuotient F w g
  desc := fun f h => ((wordQuotient_existsUnique_iff F w f).mpr fun g => h _ ⟨g,rfl⟩).exists

namespace System
variable (D E : System C) {Z : C}

instance split : IsSplitEpi D.quotient :=
  let := FusionCategory.projective ℂ D.target
  IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 D.target) D.quotient, Projective.factorThru_comp _ _⟩

theorem desc_first (U : C) (f : D.source ⊗ U ⟶ Z)
    (h : ∀ s ∈ D.motions, s ▷ U ≫ f = f) :
    ∃ g : D.target ⊗ U ⟶ Z, D.quotient ▷ U ≫ g = f := by
  let e := tensorRightHomEquiv D.source U (Uᘁ) Z
  have hin (s) (hs : s ∈ D.motions) : s ≫ e f = e f := by
    apply e.symm.injective
    rw [tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply,h _ hs]
  obtain ⟨g,hg⟩ := D.desc _ hin
  exact ⟨(tensorRightHomEquiv D.target U (Uᘁ) Z).symm g,by
    rw [← tensorRightHomEquiv_symm_naturality,hg,Equiv.symm_apply_apply]⟩

theorem desc_last (U : C) (f : U ⊗ D.source ⟶ Z)
    (h : ∀ s ∈ D.motions, U ◁ s ≫ f = f) :
    ∃ g : U ⊗ D.target ⟶ Z, U ◁ D.quotient ≫ g = f := by
  let e := tensorLeftHomEquiv D.source (ᘁU) U Z
  have hin (s) (hs : s ∈ D.motions) : s ≫ e f = e f := by
    apply e.symm.injective
    rw [tensorLeftHomEquiv_symm_naturality,Equiv.symm_apply_apply,h _ hs]
  obtain ⟨g,hg⟩ := D.desc _ hin
  exact ⟨(tensorLeftHomEquiv D.target (ᘁU) U Z).symm g,by
    rw [← tensorLeftHomEquiv_symm_naturality,hg,Equiv.symm_apply_apply]⟩

def tensor : System C where
  source := D.source ⊗ E.source
  target := D.target ⊗ E.target
  quotient := D.quotient ⊗ₘ E.quotient
  epi := by
    have : IsSplitEpi (D.quotient ⊗ₘ E.quotient) :=
      IsSplitEpi.mk' ⟨section_ D.quotient ⊗ₘ section_ E.quotient, by
        rw [tensorHom_comp_tensorHom,IsSplitEpi.id,IsSplitEpi.id,id_tensorHom_id]⟩
    infer_instance
  motions := (fun s => s ▷ E.source) '' D.motions ∪ (fun s => D.source ◁ s) '' E.motions
  fixed := by
    rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    · rw [whiskerRight_comp_tensorHom,D.fixed _ hs]
    · rw [whiskerLeft_comp_tensorHom,E.fixed _ hs]
  desc := by
    intro Z f h
    obtain ⟨g,hg⟩ := D.desc_first E.source f fun s hs => h _ (Or.inl ⟨s,hs,rfl⟩)
    have hi (s) (hs : s ∈ E.motions) : D.target ◁ s ≫ g = g := by
      have : IsSplitEpi (D.quotient ▷ E.source) :=
        IsSplitEpi.mk' ⟨section_ D.quotient ▷ E.source,by
          rw [← comp_whiskerRight,IsSplitEpi.id,id_whiskerRight]⟩
      apply (cancel_epi (D.quotient ▷ E.source)).mp
      rw [← whisker_exchange_assoc,hg]
      exact h _ (Or.inr ⟨s,hs,rfl⟩)
    obtain ⟨k,hk⟩ := E.desc_last D.target g hi
    exact ⟨k,by rw [tensorHom_def,Category.assoc,hk,hg]⟩

theorem onto (S : C) (v : S ⟶ D.target) : ∃ u : S ⟶ D.source, u ≫ D.quotient = v :=
  ⟨v ≫ section_ D.quotient,by rw [Category.assoc,IsSplitEpi.id,Category.comp_id]⟩

/-- Invariant covectors on the entire multiplicity space come from
the quotient. There is no spanning assumption by decomposable columns. -/
theorem descend_covector (S : C) [Simple S] (ξ : Module.Dual ℂ (S ⟶ D.source))
    (h : ∀ s ∈ D.motions, ∀ v, ξ (v ≫ s) = ξ v) :
    ∃! η : Module.Dual ℂ (S ⟶ D.target), ∀ v, η (v ≫ D.quotient) = ξ v := by
  obtain ⟨f,rfl⟩ := (simplePairingEquiv ℂ S D.source).surjective ξ
  have he (s) (hs : s ∈ D.motions) : s ≫ f = f := by
    apply (simplePairingEquiv ℂ S D.source).injective
    apply LinearMap.ext
    intro v
    change simpleScalar ℂ S (v ≫ s ≫ f) = _
    rw [← Category.assoc]
    exact h _ hs v
  obtain ⟨g,hg⟩ := D.desc f he
  have eq (v) : simplePairingEquiv ℂ S D.target g (v ≫ D.quotient) =
      simplePairingEquiv ℂ S D.source f v := by
    change simpleScalar ℂ S ((v ≫ D.quotient) ≫ g) = _
    rw [Category.assoc,hg]
    rfl
  refine ⟨_,eq,?_⟩
  intro η hη
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := D.onto S v
  exact (hη u).trans (eq u).symm

end System
end CatLib.Frobenius.Disk
