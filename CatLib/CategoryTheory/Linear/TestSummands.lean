/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:11:06 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MinimalSummand

/-! # Detecting maps by indecomposable summands

Only finite-dimensional endomorphism spaces are needed for this induction.
It applies before kernels, cokernels or finite length are available.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [Linear k C] [∀ X : C, FiniteDimensional k (X ⟶ X)]

include k in
theorem indecomposable_induction (P : C → Prop) (zero : ∀ X, IsZero X → P X)
    (indec : ∀ X, Indecomposable X → P X)
    (sum : ∀ X A B : C, (X ≅ A ⊞ B) → P A → P B → P X) (X : C) : P X := by
  classical
  induction X using WellFounded.induction
    (measure (fun X : C => Module.finrank k (X ⟶ X))).wf with
  | h X ih =>
    by_cases z : IsZero X
    · exact zero X z
    by_cases h : Indecomposable X
    · exact indec X h
    obtain ⟨A,B,e,a,b⟩ : ∃ A B : C, ∃ _ : X ≅ A ⊞ B, ¬IsZero A ∧ ¬IsZero B := by
      by_contra! bad
      exact h ⟨z,fun A B e => or_iff_not_imp_left.mpr (bad A B e)⟩
    exact sum X A B e (ih A (end_dim_lt_of_biprod k e b))
      (ih B (end_dim_lt_of_biprod k (e ≪≫ biprod.braiding _ _) a))

variable {A B X Y : C}

include k in
/-- Test both incoming and outgoing morphisms on indecomposable retracts. -/
theorem zero_on_retracts (f : X ⟶ A) (g : B ⟶ X)
    (h : ∀ U : C, Indecomposable U → ∀ r : Retract U X, r.i ≫ f = 0 ∧ g ≫ r.r = 0) :
    f = 0 ∧ g = 0 := by
  induction X using indecomposable_induction k (C := C) with
  | zero X z => exact ⟨z.eq_of_src _ _,z.eq_of_tgt _ _⟩
  | indec X i =>
    simpa using h X i (.refl X)
  | sum X U V e iu iv =>
    let a : Retract U X := ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
    let b : Retract V X := ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
    obtain ⟨fa,ga⟩ := iu (a.i ≫ f) (g ≫ a.r) (fun W i r => by
      simpa only [Retract.trans_i, Retract.trans_r, Category.assoc] using h W i (r.trans a))
    obtain ⟨fb,gb⟩ := iv (b.i ≫ f) (g ≫ b.r) (fun W i r => by
      simpa only [Retract.trans_i, Retract.trans_r, Category.assoc] using h W i (r.trans b))
    constructor
    · apply (cancel_epi e.inv).mp
      apply biprod.hom_ext'
      · simpa [a] using fa
      · simpa [b] using fb
    · apply (cancel_mono e.hom).mp
      apply biprod.hom_ext
      · simpa [a] using ga
      · simpa [b] using gb

include k in
theorem nonzero_on_source (f : X ⟶ A) (h : f ≠ 0) :
    ∃ U : C, Indecomposable U ∧ ∃ r : Retract U X, r.i ≫ f ≠ 0 := by
  by_contra! bad
  exact h (zero_on_retracts k f (0 : A ⟶ X) fun U i r => ⟨bad U i r,zero_comp⟩).1

include k in
theorem nonzero_on_target (f : A ⟶ X) (h : f ≠ 0) :
    ∃ U : C, Indecomposable U ∧ ∃ r : Retract U X, f ≫ r.r ≠ 0 := by
  by_contra! bad
  exact h (zero_on_retracts k (0 : X ⟶ A) f fun U i r => ⟨comp_zero,bad U i r⟩).2

variable [IsIdempotentComplete C]

/-- Splitting one way suffices for a nonzero map between indecomposables. -/
theorem iso_of_left_inverse (h : Indecomposable Y) (f : X ⟶ Y) (ne : f ≠ 0)
    (g : Y ⟶ X) (left : f ≫ g = 𝟙 X) : IsIso f := by
  have eq : (g ≫ f) ≫ g ≫ f = g ≫ f := by simp only [Category.assoc, reassoc_of% left]
  rcases idempotent_trivial h _ eq with z | r
  · exact (ne (by rw [← Category.id_comp f, ← left, Category.assoc, z, comp_zero])).elim
  · exact ⟨g,left,r⟩

theorem iso_of_right_inverse (h : Indecomposable X) (f : X ⟶ Y) (ne : f ≠ 0)
    (g : Y ⟶ X) (right : g ≫ f = 𝟙 Y) : IsIso f := by
  have eq : (f ≫ g) ≫ f ≫ g = f ≫ g := by simp only [Category.assoc, reassoc_of% right]
  rcases idempotent_trivial h _ eq with z | l
  · exact (ne (by rw [← Category.comp_id f, ← right, ← Category.assoc, z, zero_comp])).elim
  · exact ⟨g,l,right⟩

end CatLib
