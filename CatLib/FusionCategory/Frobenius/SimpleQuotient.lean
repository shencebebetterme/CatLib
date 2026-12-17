/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:36:50 +08:00
-/
module

public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A simple right quotient of a braided commutative algebra

For the braided commutative case of Lemma 2.2 of Hexagon 2612.01644v2,
a nonzero algebra with epimorphic multiplication admits a nonzero quotient
with no nonzero proper right ideals. No unit is used. The dimension of
the endomorphism space strictly decreases at every proper quotient step.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A Y : C}

namespace SimpleQuotient

/-- Extend a quotient endomorphism to the original object by zero on
the kernel. The extension is injective and misses the identity. -/
theorem end_finrank_lt (j : Y ⟶ A) (hj : j ≠ 0) (s : cokernel j ⟶ A)
    (hs : s ≫ cokernel.π j = 𝟙 _) :
    Module.finrank k (cokernel j ⟶ cokernel j) < Module.finrank k (A ⟶ A) := by
  let i : (cokernel j ⟶ cokernel j) →ₗ[k] (A ⟶ A) :=
    (Linear.leftComp k A (cokernel.π j)).comp (Linear.rightComp k (cokernel j) s)
  have hi : Function.Injective i := by
    intro f g h
    change cokernel.π j ≫ f ≫ s = cokernel.π j ≫ g ≫ s at h
    have u := congrArg (· ≫ cokernel.π j) ((cancel_epi (cokernel.π j)).mp h)
    simpa only [Category.assoc, hs, Category.comp_id] using u
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) ?_
  intro e
  obtain ⟨f, hf⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp hi (𝟙 A)
  change cokernel.π j ≫ f ≫ s = 𝟙 A at hf
  have h := congrArg (j ≫ ·) hf
  rw [cokernel.condition_assoc, zero_comp, Category.comp_id] at h
  exact hj h.symm

variable (m : A ⊗ A ⟶ A) (j : Y ⟶ A) (a : Y ⊗ A ⟶ Y)
    (h : a ≫ j = j ▷ A ≫ m)
    (s : cokernel j ⟶ A) (hs : s ≫ cokernel.π j = 𝟙 _)
local notation "Q" => cokernel j
local notation "q" => cokernel.π j

include h hs in
theorem project_left : (q ≫ s) ▷ A ≫ m ≫ q = m ≫ q := by
  let adj := tensorRightAdjunction A (Aᘁ)
  let f := adj.homEquiv A Q (m ≫ q)
  have hf : j ≫ f = 0 := by
    unfold f
    rw [← Adjunction.homEquiv_naturality_left]
    change adj.homEquiv _ _ (j ▷ A ≫ m ≫ q) = _
    rw [← Category.assoc, ← h, Category.assoc, cokernel.condition, comp_zero,
      Adjunction.homAddEquiv_zero]
  have hd : q ≫ cokernel.desc _ f hf = f := cokernel.π_desc ..
  apply (adj.homEquiv _ _).injective
  change adj.homEquiv _ _ ((tensorRight A).map (q ≫ s) ≫ _) = f
  rw [Adjunction.homEquiv_naturality_left]
  change (q ≫ s) ≫ f = f
  rw [← hd, Category.assoc, ← Category.assoc s, hs, Category.id_comp]

variable [BraidedCategory C] (hc : (β_ A A).hom ≫ m = m)

include h hs hc in
theorem project_right : A ◁ (q ≫ s) ≫ m ≫ q = m ≫ q := by
  apply (cancel_epi (β_ A A).hom).mp
  rw [← braiding_naturality_left_assoc, reassoc_of% hc,
    project_left k m j a h s hs]

include h hs hc in
/-- Descending through a right ideal is possible on both tensor factors
by braided commutativity. -/
theorem descend : (q ⊗ₘ q) ≫ (s ⊗ₘ s) ≫ m ≫ q = m ≫ q := by
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_def, Category.assoc,
    project_right k m j a h s hs hc, project_left k m j a h s hs]

include h hs hc in
/-- The cokernel of a right ideal inherits an associative, epimorphic
and braided commutative product. -/
theorem quotient [Epi m] (ha : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m) :
    ∃ u : Q ⊗ Q ⟶ Q, Epi u ∧
      u ▷ Q ≫ u = (α_ Q Q Q).hom ≫ Q ◁ u ≫ u ∧
      (β_ Q Q).hom ≫ u = u ∧ (q ⊗ₘ q) ≫ u = m ≫ q := by
  let u := (s ⊗ₘ s) ≫ m ≫ q
  have hu : (q ⊗ₘ q) ≫ u = m ≫ q := descend k m j a h s hs hc
  refine ⟨u, epi_of_epi_fac hu, ?_, ?_, hu⟩
  · have : Epi ((q ⊗ₘ q) ⊗ₘ q) := by
      refine epi_of_epi_fac (f := ((s ⊗ₘ s) ⊗ₘ s)) (h := 𝟙 _) ?_
      simp only [tensorHom_comp_tensorHom, hs, id_tensorHom_id]
    apply (cancel_epi ((q ⊗ₘ q) ⊗ₘ q)).mp
    rw [tensorHom_comp_whiskerRight_assoc, hu, ← whiskerRight_comp_tensorHom_assoc, hu,
      associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, hu,
      ← whiskerLeft_comp_tensorHom_assoc, hu, reassoc_of% ha]
  · unfold u
    rw [← braiding_naturality_assoc, reassoc_of% hc]

end SimpleQuotient

variable [BraidedCategory C]

/-- The quotient projection is an epimorphism intertwining the two
multiplications. Simplicity here is simplicity as a right ideal. -/
theorem exists_simple_quotient_map {A : C} (m : A ⊗ A ⟶ A) [Epi m] (hn : 𝟙 A ≠ 0)
    (ha : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m)
    (hc : (β_ A A).hom ≫ m = m) :
    ∃ (X : C) (u : X ⊗ X ⟶ X) (q : A ⟶ X), Epi q ∧ (q ⊗ₘ q) ≫ u = m ≫ q ∧
      𝟙 X ≠ 0 ∧ Epi u ∧ u ▷ X ≫ u = (α_ X X X).hom ≫ X ◁ u ≫ u ∧
      (β_ X X).hom ≫ u = u ∧
      ∀ {Y} (j : Y ⟶ X) [Mono j], j ≠ 0 →
        (∃ a : Y ⊗ X ⟶ Y, a ≫ j = j ▷ X ≫ u) → Epi j := by
  classical
  by_cases simple : ∀ {Y} (j : Y ⟶ A) [Mono j], j ≠ 0 →
      (∃ a : Y ⊗ A ⟶ Y, a ≫ j = j ▷ A ≫ m) → Epi j
  · exact ⟨A, m, 𝟙 A, inferInstance, by simp, hn, inferInstance, ha, hc, simple⟩
  push Not at simple
  obtain ⟨Y, j, _, hj, ⟨a, he⟩, hp⟩ := simple
  let : Projective (cokernel j) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let s := Projective.factorThru (𝟙 (cokernel j)) (cokernel.π j)
  have hs : s ≫ cokernel.π j = 𝟙 _ := Projective.factorThru_comp _ _
  have nz : 𝟙 (cokernel j) ≠ 0 := by
    intro hz
    apply hp
    apply Abelian.epi_of_cokernel_π_eq_zero
    exact (Category.comp_id _).symm.trans (by rw [hz, comp_zero])
  obtain ⟨v, hv, va, vc, eq⟩ := SimpleQuotient.quotient k m j a he s hs hc ha
  obtain ⟨X, u, q, hq, qu, rest⟩ := exists_simple_quotient_map v nz va vc
  refine ⟨X, u, cokernel.π j ≫ q, inferInstance, ?_, rest⟩
  rw [← tensorHom_comp_tensorHom, Category.assoc, qu, ← Category.assoc, eq, Category.assoc]
termination_by Module.finrank k (A ⟶ A)
decreasing_by exact SimpleQuotient.end_finrank_lt k j hj s hs

/-- A counterexample to the braided commutative case of Lemma 2.2 can
be taken simple as a right ideal. -/
theorem exists_simple_quotient (m : A ⊗ A ⟶ A) [Epi m] (hn : 𝟙 A ≠ 0)
    (ha : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m)
    (hc : (β_ A A).hom ≫ m = m) (hu : ∀ f : 𝟙_ C ⟶ A, f = 0) :
    ∃ (X : C) (u : X ⊗ X ⟶ X), 𝟙 X ≠ 0 ∧ Epi u ∧
      u ▷ X ≫ u = (α_ X X X).hom ≫ X ◁ u ≫ u ∧ (β_ X X).hom ≫ u = u ∧
      (∀ f : 𝟙_ C ⟶ X, f = 0) ∧
      ∀ {Y} (j : Y ⟶ X) [Mono j], j ≠ 0 →
        (∃ a : Y ⊗ X ⟶ Y, a ≫ j = j ▷ X ≫ u) → Epi j := by
  obtain ⟨X, u, q, hq, _, nz, ep, assoc, braid, simple⟩ :=
    exists_simple_quotient_map k m hn ha hc
  refine ⟨X, u, nz, ep, assoc, braid, ?_, simple⟩
  intro f
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  rw [← Projective.factorThru_comp f q, hu (Projective.factorThru f q), zero_comp]

end CatLib.Frobenius
