/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.BiequivalenceCancellation
public import CatLib.TwoCategory.StrictEquivalence
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ZeroObject
public import CatLib.TwoCategory.Classification.Gray.StrictFunctors
public import CatLib.TwoCategory.Classification.Sections.Functors
public import CatLib.TwoCategory.Classification.Sections.Linear

@[expose] public section
/-!
# Equivalences among strict 2-functors

Composition laws for the strict 2-functors that are equivalences, and their invariance under
transformations whose components are equivalences.
-/

universe w u

open CategoryTheory Bicategory CatLib.TwoCategory

namespace CatLib.HigherCategory.CoherentSections

export CategoryTheory.Functor (isEquivalence_middle)
export LinearTwoFun (isEquivalence_id)

/-- If a composite and its second factor are equivalences then so is the first factor. -/
theorem isEquivalence_of_comp_right {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    (hg : Bicategory.IsEquivalence g) (h : Bicategory.IsEquivalence (f ≫ g)) :
    Bicategory.IsEquivalence f := by
  obtain ⟨g', hg', ⟨η⟩, -⟩ := hg.exists_inverse
  exact .of_iso (α_ f g g' ≪≫ whiskerLeftIso f η.symm ≪≫ ρ_ f) (h.comp hg')

variable {k : Type w} [Field k] {A B C D : LinearTwoCat.{w, u} k} {F : A → B} {G : B → C}
  {H : C → D}

theorem isEquivalence_iff {Φ : LinearTwoFun A B F} : Φ.IsEquivalence ↔
    (∀ a b, (Φ.map a b).IsEquivalence) ∧
      ∀ b : B, ∃ (a : A) (e : F a ⟶ b), Bicategory.IsEquivalence e := by
  rw [LinearTwoFun.isEquivalence_iff_isBiequivalence]
  exact IsBiequivalence.criterion Φ.toPseudofunctor

/-- Strict 2-functors that are equivalences on 1-morphisms reflect equivalences. -/
theorem isEquivalence_of_map (Φ : LinearTwoFun A B F)
    (hΦ : ∀ a b, (Φ.map a b).IsEquivalence) {a b : A} {f : a ⟶ b}
    (h : Bicategory.IsEquivalence ((Φ.map a b).obj f)) : Bicategory.IsEquivalence f :=
  (isEquivalence_map_iff Φ.toPseudofunctor hΦ (f := f)).mp h

/-- Strict 2-functors that are equivalences on 1-morphisms reflect equivalence of objects. -/
theorem exists_isEquivalence_of_map (Φ : LinearTwoFun A B F)
    (hΦ : ∀ a b, (Φ.map a b).IsEquivalence) {a b : A} {f : F a ⟶ F b}
    (h : Bicategory.IsEquivalence f) : ∃ g : a ⟶ b, Bicategory.IsEquivalence g :=
  have := hΦ a b
  ⟨(Φ.map a b).objPreimage f,
    isEquivalence_of_map Φ hΦ (.of_iso ((Φ.map a b).objObjPreimageIso f).symm h)⟩

alias isEquivalence_comp := LinearTwoFun.IsEquivalence.comp

theorem isEquivalence_of_comp {Φ : LinearTwoFun A B F} {Ψ : LinearTwoFun B C G}
    (h : (Φ.comp Ψ).IsEquivalence) (h' : Ψ.IsEquivalence) : Φ.IsEquivalence := by
  rw [LinearTwoFun.comp_isEquivalence_iff] at h
  rw [LinearTwoFun.isEquivalence_iff_isBiequivalence] at h' ⊢
  exact h.of_comp_right h'

/-- The first of three strict 2-functors is an equivalence if the composites of neighbours are. -/
theorem isEquivalence_first {Φ : LinearTwoFun A B F} {Ψ : LinearTwoFun B C G}
    {Θ : LinearTwoFun C D H} (h : (Φ.comp Ψ).IsEquivalence) (h' : (Ψ.comp Θ).IsEquivalence) :
    Φ.IsEquivalence := by
  rw [LinearTwoFun.comp_isEquivalence_iff] at h h'
  rw [LinearTwoFun.isEquivalence_iff_isBiequivalence]
  exact h.first h'

/-- Strict 2-functors that are joined by equivalences are equivalences together. -/
theorem isEquivalence_of_transformation {F' : A → B} {Φ : LinearTwoFun A B F}
    {Ψ : LinearTwoFun A B F'} (e : ∀ a, F a ⟶ F' a) (he : ∀ a, Bicategory.IsEquivalence (e a))
    (n : ∀ a b, Φ.map a b ⋙ postcomp _ (e b) ≅ Ψ.map a b ⋙ precomp _ (e a)) :
    Φ.IsEquivalence ↔ Ψ.IsEquivalence := by
  rw [LinearTwoFun.isEquivalence_iff_isBiequivalence, LinearTwoFun.isEquivalence_iff_isBiequivalence]
  exact IsBiequivalence.iff_of_comparisons e he n

end CatLib.HigherCategory.CoherentSections
