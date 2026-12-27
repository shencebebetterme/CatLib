/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The endomorphisms of the unit of a fusion 2-category form a fusion category.
-/
public import CatLib.CategoryTheory.Bicategory.HomModule.Action

@[expose] public section
open CatLib
/-! # Endomorphisms of an object with simple identity -/

universe w w' v u

open CategoryTheory CategoryTheory.Limits Bicategory

namespace CatLib.TwoCategory

variable {B : Type u} [Bicategory.{w', v} B]

/-- An adjunction of 1-endomorphisms is an exact pairing in their monoidal category. -/
@[reducible]
def exactPairingEnd {a : B} {f g : a ⟶ a} (adj : Bicategory.Adjunction f g) :
    ExactPairing (C := EndMonoidal a) f g where
  coevaluation' := adj.unit
  evaluation' := adj.counit
  coevaluation_evaluation' := by
    change g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv
    rw [← adj.right_triangle]
    bicategory
  evaluation_coevaluation' := by
    change adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv
    rw [← adj.left_triangle]
    bicategory

/-- The category of 1-endomorphisms of an object is rigid when they all have adjoints. -/
theorem nonempty_rigidCategory_end {a : B} (h : ∀ f : a ⟶ a, HasAdjoints f) :
    Nonempty (RigidCategory (EndMonoidal a)) := by
  have hr (X : EndMonoidal a) : Nonempty (HasRightDual X) := by
    obtain ⟨g, ⟨adj⟩⟩ := (h X).1
    exact ⟨@HasRightDual.mk _ _ _ X g (exactPairingEnd adj)⟩
  have hl (X : EndMonoidal a) : Nonempty (HasLeftDual X) := by
    obtain ⟨g, ⟨adj⟩⟩ := (h X).2
    exact ⟨@HasLeftDual.mk _ _ _ X g (exactPairingEnd adj)⟩
  exact ⟨{ rightDual := fun X => (hr X).some, leftDual := fun X => (hl X).some }⟩

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]

section Linearity

variable (k) (a : B)

include k in
/-- Composition of 1-endomorphisms is additive in each variable. -/
theorem monoidalPreadditive_end : MonoidalPreadditive (EndMonoidal a) where
  whiskerLeft_add {X _ _} f g := CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add X f g
  add_whiskerRight {X _ _} f g := CatLib.TwoCategory.LocallyAdditive.add_whiskerRight f g X
  whiskerLeft_zero {X Y Z} := by
    have h := CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul X (0 : k) (0 : Y ⟶ Z)
    rw [zero_smul, zero_smul] at h
    exact h
  zero_whiskerRight {X Y Z} := by
    have h := CatLib.TwoCategory.LocallyLinear.smul_whiskerRight (0 : k) (0 : Y ⟶ Z) X
    rw [zero_smul, zero_smul] at h
    exact h

/-- Composition of 1-endomorphisms is bilinear. -/
theorem monoidalLinear_end :
    haveI := monoidalPreadditive_end k a
    MonoidalLinear k (EndMonoidal a) :=
  haveI := monoidalPreadditive_end k a
  { whiskerLeft_smul := fun X _ _ r f => CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul X r f
    smul_whiskerRight := fun r {_ _} f X => CatLib.TwoCategory.LocallyLinear.smul_whiskerRight r f X }

end Linearity

/-- The category of 1-endomorphisms of an object is multifusion when it is finite semisimple and
they all have adjoints. -/
theorem isMultifusion_end {a : B} (h : Linear.IsFiniteSemisimple k (a ⟶ a))
    (hadj : ∀ f : a ⟶ a, HasAdjoints f) : CatLib.AdmitsMultifusion k (EndMonoidal a) := by
  classical
  have := h.1
  obtain ⟨s, hs⟩ := h.exists_finset
  refine SemisimpleAbelian.isMultifusion_of_schur k (fun X : a ⟶ a => Simple X)
    (fun hS hT t ht => ?_) (fun S T _ _ => h.finiteDimensional_hom S T) (fun X => ?_)
    (fun j => (s.equivFin.symm j).1) (fun A hA => Or.inr ?_)
    (nonempty_rigidCategory_end hadj) (monoidalPreadditive_end k a) (monoidalLinear_end k a)
  · exact h.isIso_of_ne_zero hS hT ht
  · obtain ⟨n, S, c, hS, hc, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose X
    let e := e₀.symm
    exact ⟨n, S, c, hS, hc, ⟨e.symm⟩⟩
  · obtain ⟨S, hS, ⟨e⟩⟩ := hs A hA
    exact ⟨s.equivFin ⟨S, hS⟩, ⟨e ≪≫ eqToIso (by rw [Equiv.symm_apply_apply])⟩⟩

end CatLib.TwoCategory
