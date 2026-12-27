/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Lying in the same component is an equivalence relation on the simple objects of a presemisimple
2-category.
-/
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ComponentDim
public import CatLib.CategoryTheory.Bicategory.Presemisimple.Simple
public import CatLib.CategoryTheory.Bicategory.Presemisimple.Unfold

@[expose] public section
/-! # Components of a presemisimple 2-category -/

universe w' w v u

namespace CategoryTheory.Bicategory

open Limits

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

section Additive

variable [CatLib.TwoCategory.LocallyAdditive C]

/-- The counit of an adjunction whose left adjoint is not zero is not zero. -/
theorem Adjunction.counit_ne_zero {a b : C} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r)
    (hf : ¬IsZero f) : adj.counit ≠ 0 := by
  intro h
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  rw [leftZigzag, h, CatLib.TwoCategory.LocallyAdditive.whiskerLeft_zero] at t
  simp only [bicategoricalComp, comp_zero] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

/-- The unit of an adjunction whose left adjoint is not zero is not zero. -/
theorem Adjunction.unit_ne_zero {a b : C} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r)
    (hf : ¬IsZero f) : adj.unit ≠ 0 := by
  intro h
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  rw [leftZigzag, h, CatLib.TwoCategory.LocallyAdditive.zero_whiskerRight] at t
  simp only [bicategoricalComp, zero_comp] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

/-- The right adjoint of a 1-morphism that is not zero is not zero. -/
theorem Adjunction.not_isZero_right {a b : C} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r)
    (hf : ¬IsZero f) : ¬IsZero r := by
  intro hr
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  have hz : IsZero ((f ≫ r) ≫ f) :=
    CatLib.TwoCategory.LocallyAdditive.isZero_whiskerRight f
      (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerLeft f hr)
  rw [leftZigzag, hz.eq_zero_of_tgt (adj.unit ▷ f)] at t
  simp only [bicategoricalComp, zero_comp] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

end Additive

omit [∀ a b : C, Preadditive (a ⟶ b)] in
/-- A simple object lies in its own component: it is not a zero object, so one of its
1-endomorphisms is not zero. -/
theorem SameComponent.refl (X : {X : C // IsSimple X}) : SameComponent X X :=
  exists_not_isZero_of_not_isZeroObject X.2.1

section Presemisimple

variable {k : Type w'} [Field k] [∀ a b : C, Linear k (a ⟶ b)] [LocallyFiniteLinear k C]
  {X Y Z : {X : C // IsSimple X}}

/-- In a presemisimple 2-category, lying in the same component is symmetric: a non-zero
1-morphism has a non-zero right adjoint. -/
theorem SameComponent.symm (hC : Presemisimple k C) (h : SameComponent X Y) :
    SameComponent Y X := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨⟨r, adj⟩⟩ := (hC.isLeftAdjoint f).nonempty
  have := hC.isLocallySemisimple
  exact ⟨r, adj.not_isZero_right hf⟩

/-- In a presemisimple 2-category, lying in the same component is transitive: the composite of
two non-zero 1-morphisms between simple objects is not zero. -/
theorem SameComponent.trans (hC : Presemisimple k C) (h₁ : SameComponent X Y)
    (h₂ : SameComponent Y Z) : SameComponent X Z := by
  have := hC.isLocallySemisimple
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f ≫ g, fun hfg => ?_⟩
  obtain ⟨⟨r, adjf⟩⟩ := (hC.isLeftAdjoint f).nonempty
  obtain ⟨⟨s, adjg⟩⟩ := (hC.isLeftAdjoint g).nonempty
  -- the 2-morphism `ε_f ≫ η_g` of `r ≫ f ⟶ g ≫ s` factors through the zero 1-morphism
  -- `(r ≫ f) ≫ (g ≫ s)`
  have hz : IsZero ((r ≫ f) ≫ (g ≫ s)) :=
    (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerLeft r
      (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerRight s hfg)).of_iso
      (α_ r f (g ≫ s) ≪≫ whiskerLeftIso r (α_ f g s).symm)
  have hzero : adjf.counit ≫ adjg.unit = 0 := by
    have ex := whisker_exchange adjf.counit adjg.unit
    rw [hz.eq_zero_of_tgt ((r ≫ f) ◁ adjg.unit), zero_comp, whiskerRight_id,
      id_whiskerLeft] at ex
    have := congrArg (fun x => (ρ_ (r ≫ f)).inv ≫ x ≫ (λ_ (g ≫ s)).hom) ex
    simpa [unitors_inv_equal] using this.symm
  -- but `ε_f` and `η_g` are non-zero 2-morphisms to and from the simple 1-morphism `𝟙 Y`
  have hY : Simple (𝟙 Y.1) := hC.simple_id_of_isSimple Y.2
  have hss := IsLocallySemisimple.isSemisimpleCategory (B := C) Y.1 Y.1
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose (r ≫ f)
  let e := e₀.symm
  obtain ⟨m, T, b', hT, ⟨hb'⟩, ⟨e'₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose (g ≫ s)
  let e' := e'₀.symm
  have hε : e.hom ≫ adjf.counit ≠ 0 := fun h0 =>
    adjf.counit_ne_zero hf (by simpa using congrArg (e.inv ≫ ·) h0)
  have hη : adjg.unit ≫ e'.inv ≠ 0 := fun h0 =>
    adjg.unit_ne_zero hg (by simpa using congrArg (· ≫ e'.hom) h0)
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.hom ≫ adjf.counit ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hε
    rw [← Category.id_comp (e.hom ≫ adjf.counit), ← IsBilimit.total hb, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hc j, comp_zero]
  obtain ⟨j, hj⟩ : ∃ j, (adjg.unit ≫ e'.inv) ≫ b'.π j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hη
    rw [← Category.comp_id (adjg.unit ≫ e'.inv), ← IsBilimit.total hb', Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [← Category.assoc, hc l, zero_comp]
  have hS' := hS i
  have hT' := hT j
  apply CatLib.HasSchurDecomposition.comp_ne_zero hi hj
  simp only [Category.assoc]
  rw [reassoc_of% hzero, zero_comp, comp_zero, comp_zero]

variable (C) in
/-- In a presemisimple 2-category, lying in the same component is an equivalence relation on the
simple objects. -/
theorem sameComponent_equivalence (hC : Presemisimple k C) :
    _root_.Equivalence (SameComponent (C := C)) :=
  ⟨SameComponent.refl, SameComponent.symm hC, SameComponent.trans hC⟩

/-- In a presemisimple 2-category, two simple objects have the same class in the set of
components exactly when they lie in the same component. -/
theorem simpleComponents_mk_eq_iff (hC : Presemisimple k C) :
    (Quot.mk SameComponent X : SimpleComponents C) = Quot.mk SameComponent Y ↔
      SameComponent X Y :=
  ⟨fun h => (sameComponent_equivalence C hC).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

end Presemisimple

end CategoryTheory.Bicategory
