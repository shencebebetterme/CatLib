/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:16:32 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.InvariantPairing
public import CatLib.RepresentationTheory.OrientedBrauer.FiniteHom
public import CatLib.TensorCategory.Ribbon.RibbonTrace
public import CatLib.CategoryTheory.Monoidal.KaroubiRigidity

/-! # Generic trace nondegeneracy in the completed Brauer categories

First test maps out of the unit by projecting a finite sum to each of
its word components. Bending the input of an arbitrary morphism then
gives nondegeneracy for the categorical trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits Idempotents AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

variable {k : Type} [Field k] {t : k} {σ : Option k} {V W : Completed t σ}
local notation "I" => inclusion (Word t σ)
local notation "C" => Completed t σ

theorem detect_word (f : V ⟶ W)
    (h : ∀ Y : Word t σ, ∀ a : W ⟶ (I).obj Y, f ≫ a = 0) : f = 0 := by
  let A := fun i => (I).obj (W.X.X i)
  let e := Mat_.additiveObjIsoBiproduct (toKaroubi (Mat_ (Word t σ))) W.X
  apply (cancel_mono W.retract.i).mp
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  simpa only [Category.assoc,zero_comp] using!
    h (W.X.X i) (W.retract.i ≫ e.hom ≫ biproduct.π A i)

variable [CharZero k] [IsAlgClosed k]

theorem completed_invariant_pairing (s : Standard σ) (ht : ∀ n : ℤ, t ≠ (n:k))
    (f : 𝟙_ (C) ⟶ W) (h : ∀ g : W ⟶ 𝟙_ (C), f ≫ g = 0) : f = 0 := by
  apply detect_word
  intro Y a
  change (I).obj (𝟙_ (Word t σ)) ⟶ W at f
  obtain ⟨b,hb⟩ := (I).map_surjective (f ≫ a)
  rw [← hb,← (I).map_zero]
  congr 1
  apply invariant_pairing_word s ht
  intro g
  apply (I).map_injective
  rw [(I).map_comp,hb,Category.assoc,(I).map_zero]
  exact h (a ≫ (I).map g)

private theorem cap_representation {D : Type*} [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] {X Y Z : D} [ExactPairing X Z] (v : Y ⊗ Z ⟶ 𝟙_ D) :
    ∃ g : Y ⟶ X, v = g ▷ Z ≫ (β_ X Z).hom ≫ ε_ X Z := by
  let p := BraidedCategory.exactPairing_swap X Z
  let : HasRightDual Z := { rightDual := X, exact := p }
  let E := tensorRightHomEquiv Y Z (Zᘁ : D) (𝟙_ D)
  let g := E v ≫ (λ_ (Zᘁ : D)).hom
  refine ⟨g,?_⟩
  symm
  apply E.injective
  exact (tensorRightHomEquiv_whiskerRight_comp_evaluation g).trans (by simp [g])

/-- The symmetric trace pairing is nondegenerate, including on summands
of arbitrary finite direct sums. -/
theorem trace_detects (s : Standard σ) (ht : ∀ n : ℤ, t ≠ (n:k)) (f : V ⟶ W)
    (h : ∀ g : W ⟶ V, ((symmetricRibbon (C)).trace (f ≫ g)).asHom = 0) :
    f = 0 := by
  let Z := (Vᘁ : (C))
  have e : η_ V Z ≫ f ▷ Z = 0 := by
    apply completed_invariant_pairing s ht
    intro v
    obtain ⟨g,rfl⟩ := cap_representation (X := V) v
    have q := h g
    rw [RibbonStructure.trace_eq_closure] at q
    change η_ V Z ≫ ((f ≫ g) ≫ 𝟙 V) ▷ Z ≫ (β_ V Z).hom ≫ ε_ V Z = 0 at q
    rw [Category.comp_id,comp_whiskerRight,Category.assoc] at q
    rwa [Category.assoc]
  apply (cancel_epi (λ_ V).hom).mp
  rw [← tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := Z) f,
    ← tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := Z) (0 : V ⟶ W),
    e,MonoidalPreadditive.zero_whiskerRight,comp_zero]

/-- No nonzero morphism pairs to zero against every test morphism. -/
def NondegenerateTrace (t : k) (σ : Option k) : Prop :=
  ∀ {V W : Completed t σ} (f : V ⟶ W),
    (∀ g : W ⟶ V, ((symmetricRibbon (Completed t σ)).trace (f ≫ g)).asHom = 0) → f = 0

omit [CharZero k] [IsAlgClosed k] in
theorem nonzero_pair (nd : NondegenerateTrace t σ) (f : V ⟶ W)
    (ne : f ≠ 0) : ∃ g : W ⟶ V, f ≫ g ≠ 0 ∧ g ≫ f ≠ 0 := by
  by_contra! bad
  apply ne
  apply nd
  intro g
  by_cases z : f ≫ g = 0
  · rw [z,RibbonStructure.trace_eq_closure,zero_comp,
      MonoidalPreadditive.zero_whiskerRight,zero_comp,comp_zero]
  · rw [RibbonStructure.trace_cyclic,bad g z,RibbonStructure.trace_eq_closure,zero_comp,
      MonoidalPreadditive.zero_whiskerRight,zero_comp,comp_zero]

end CatLib.OrientedBrauer
