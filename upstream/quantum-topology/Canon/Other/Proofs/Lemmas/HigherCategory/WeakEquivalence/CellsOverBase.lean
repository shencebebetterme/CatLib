/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.ExtensionOverSimplices
public import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial
public import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration

@[expose] public section
/-! # Weak equivalences cell by cell over a base -/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.IsWeakEquivalence

variable {B V Z : SSet.{u}}

/-- Maps into a Kan complex extend from a union of products one of whose inclusions is a weak
equivalence. -/
theorem exists_extension_unionProd [SSet.KanComplex Z] {C : B.Subcomplex}
    (hC : IsWeakEquivalence C.ι) (V' : V.Subcomplex) (f : (C.unionProd V' : SSet.{u}) ⟶ Z) :
    ∃ g : B ⊗ V ⟶ Z, (C.unionProd V').ι ≫ g = f := by
  have := rlp_monomorphisms_pre_app_of_isWeakEquivalence C.ι hC (Z := Z) inferInstance V'.ι
    (inferInstanceAs (Mono _))
  have sq : CommSq (curry (SSet.Subcomplex.unionProd.ι₁ C V' ≫ f)) V'.ι ((pre C.ι).app Z)
      (curry (SSet.Subcomplex.unionProd.ι₂ C V' ≫ f)) := ⟨by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, ← Category.assoc, (SSet.Subcomplex.unionProd.isPushout C V').w]⟩
  refine ⟨uncurry sq.lift, (SSet.Subcomplex.unionProd.isPushout C V').hom_ext ?_ ?_⟩
  · rw [SSet.Subcomplex.unionProd.ι₁_ι_assoc, ← uncurry_natural_left, sq.fac_left, uncurry_curry]
  · rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_pre_app, sq.fac_right, uncurry_curry]

/-- An inclusion is a weak equivalence if maps into Kan complexes extend along its unions of
products with every inclusion. -/
theorem of_extension_unionProd {C : B.Subcomplex}
    (h : ∀ (Z V : SSet.{u}) [SSet.KanComplex Z] (V' : V.Subcomplex)
      (f : (C.unionProd V' : SSet.{u}) ⟶ Z), ∃ g : B ⊗ V ⟶ Z, (C.unionProd V').ι ≫ g = f) :
    IsWeakEquivalence C.ι := fun Z hZ ↦ by
  refine mapπ₀_bijective_of_rlp _ ?_
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let hP := SSet.Subcomplex.unionProd.isPushout C (∂Δ[n] : (Δ[n] : SSet.{_}).Subcomplex)
  have w : C.ι ▷ _ ≫ uncurry u = _ ◁ (∂Δ[n] : (Δ[n] : SSet.{_}).Subcomplex).ι ≫ uncurry v := by
    rw [← uncurry_pre_app, sq.w, uncurry_natural_left]
  obtain ⟨g, hg⟩ := h Z _ _ (hP.desc (uncurry u) (uncurry v) w)
  refine ⟨⟨⟨curry g, ?_, ?_⟩⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← SSet.Subcomplex.unionProd.ι₁_ι, Category.assoc,
      hg, hP.inl_desc]
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, ← SSet.Subcomplex.unionProd.ι₂_ι, Category.assoc,
      hg, hP.inr_desc]

end Canon.IsWeakEquivalence
