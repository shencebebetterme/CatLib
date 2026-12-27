/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:51:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceRadical
public import CatLib.CategoryTheory.Dagger.SimpleResolution
public import CatLib.FusionCategory.Unitarity.CStar.Inner

/-! # Positivity of cyclic traces in semisimple C*-categories

Resolve the identity of the source into positive simple summands. Cyclicity
reduces the resulting trace pairing to the simple-source Hermitian forms.
Keeping the range arbitrary allows the unscaled pivotal trace in End(𝟙).
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits TensorCategory
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
    [CStarCategory C] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (t : CyclicTrace ℂ C V) (v : V)
    (h : ∀ i : SimpleClass C, ∃ r : ℝ, 0 < r ∧ t.tr i.rep (𝟙 _) = (r : ℂ) • v)
    {X Y : C} (ss : IsFiniteSemisimple X)
attribute [local instance] AdmitsLocallyFinite.ofExisting
include h ss

omit h ss in
private theorem tr_summand (i : SimpleClass C) (a : X ⟶ i.rep) (f g : X ⟶ Y) :
    t.tr X ((a ≫ dagger a) ≫ f ≫ dagger g) =
      daggerInner (dagger a ≫ f) (dagger a ≫ g) • t.tr i.rep (𝟙 _) := by
  rw [Category.assoc, t.cyclic a, ← map_smul, ← comp_dagger_eq_daggerInner_smul]
  simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger, Category.assoc]

/-- A cyclic trace positive on the simple identities gives a Hermitian pairing. -/
theorem hermitian_of_simple (f g : X ⟶ Y) :
    ∃ z : ℂ, t.tr X (f ≫ dagger g) = z • v ∧
      t.tr X (g ≫ dagger f) = starRingEnd ℂ z • v := by
  let P := fun p : X ⟶ X => ∃ z : ℂ, t.tr X (p ≫ f ≫ dagger g) = z • v ∧
    t.tr X (p ≫ g ≫ dagger f) = starRingEnd ℂ z • v
  suffices a : P (𝟙 X) by simpa only [P, Category.id_comp] using a
  apply CStarCategory.simple_resolution ss
  · exact ⟨0, by simp⟩
  · rintro a b ⟨z,u,w⟩ ⟨z',u',w'⟩
    exact ⟨z + z', by simp only [Preadditive.add_comp, map_add, u, u', w, w', add_smul, and_self]⟩
  · intro i a
    obtain ⟨r, _, e⟩ := h i
    refine ⟨daggerInner (dagger a ≫ f) (dagger a ≫ g) * (r : ℂ), ?_⟩
    rw [tr_summand, tr_summand, e, smul_smul, smul_smul, map_mul, conj_daggerInner,
      Complex.conj_ofReal]
    exact ⟨rfl,rfl⟩

/-- Every nonzero morphism has strictly positive squared length. -/
theorem positive_of_simple (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ t.tr X (f ≫ dagger f) = (r : ℂ) • v := by
  let P := fun p : X ⟶ X => ∃ r : ℝ, 0 ≤ r ∧
    t.tr X (p ≫ f ≫ dagger f) = (r : ℂ) • v ∧ (r = 0 → p ≫ f = 0)
  suffices a : P (𝟙 X) by
    obtain ⟨r,hr,e,z⟩ := a
    rw [Category.id_comp] at e z
    exact ⟨r, lt_of_le_of_ne hr (fun eq => hf (z eq.symm)), e⟩
  apply CStarCategory.simple_resolution ss
  · exact ⟨0, by simp⟩
  · rintro a b ⟨r,hr,er,zr⟩ ⟨s,hs,es,zs⟩
    refine ⟨r+s, add_nonneg hr hs, ?_, ?_⟩
    · rw [Preadditive.add_comp, map_add, er, es, Complex.ofReal_add, add_smul]
    · intro e
      obtain ⟨u,w⟩ := (add_eq_zero_iff_of_nonneg hr hs).mp e
      rw [Preadditive.add_comp, zr u, zs w, add_zero]
  · intro i a
    obtain ⟨r, hr, e⟩ := h i
    let u := dagger a ≫ f
    obtain ⟨hu, im⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg u)
    have eq : ((daggerInner u u).re : ℂ) = daggerInner u u := Complex.ext rfl im
    refine ⟨(daggerInner u u).re * r, mul_nonneg hu hr.le, ?_, ?_⟩
    · rw [tr_summand, e, smul_smul, Complex.ofReal_mul, eq]
    · intro z
      have hz := (mul_eq_zero.mp z).resolve_right hr.ne'
      rw [hz, Complex.ofReal_zero] at eq
      rw [Category.assoc, (daggerInner_self_eq_zero_iff (dagger a ≫ f)).mp eq.symm, comp_zero]

end CatLib.CyclicTrace
