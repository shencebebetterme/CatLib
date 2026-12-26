/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Grothendieck.BasedRing
public import CatLib.TensorCategory.UnitComponentSimple
public import CatLib.TensorCategory.DiagonalComponent

@[expose] public section
open CatLib
/-! # The components of the unit object and the simple objects -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace UnitComponent

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The product of the idempotent of a component with an idempotent endomorphism of the unit
object is zero or the idempotent of the component. -/
theorem idem_comp_eq_zero_or_eq (c : UnitComponent C) (g : 𝟙_ C ⟶ 𝟙_ C) (hg : g ≫ g = g) :
    c.idem ≫ g = 0 ∨ c.idem ≫ g = c.idem := by
  have hcomm : g ≫ c.idem = c.idem ≫ g := unit_end_comm _ _
  have hee := c.idem_comp_idem
  have h1 : (c.idem ≫ g) ≫ (c.idem ≫ g) = c.idem ≫ g :=
    calc (c.idem ≫ g) ≫ (c.idem ≫ g) = c.idem ≫ (g ≫ c.idem) ≫ g := by
          simp only [Category.assoc]
      _ = (c.idem ≫ c.idem) ≫ (g ≫ g) := by rw [hcomm]; simp only [Category.assoc]
      _ = c.idem ≫ g := by rw [hee, hg]
  have h2 : (c.idem ≫ g) ≫ c.idem = c.idem ≫ g := by
    rw [Category.assoc, hcomm, ← Category.assoc, hee]
  have h3 : c.idem ≫ (c.idem ≫ g) = c.idem ≫ g := by rw [← Category.assoc, hee]
  rcases c.eq_zero_or_eq_zero (c.idem ≫ g) (c.idem - c.idem ≫ g) h1
      (by simp only [Preadditive.sub_comp, Preadditive.comp_sub, hee, h1, h2, h3]; abel)
      (by simp only [Preadditive.comp_sub, h1, h2, sub_self])
      (by simp only [Preadditive.sub_comp, h1, h3, sub_self])
      (by abel) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm

variable [HasKernels C]

omit [MonoidalCategory C] in
/-- An idempotent endomorphism of a simple object is zero or the identity. -/
theorem eq_zero_or_eq_id_of_simple {S : C} [Simple S] (e : S ⟶ S) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 S := by
  by_cases h : e = 0
  · exact Or.inl h
  · have : IsIso e := isIso_of_hom_simple h
    exact Or.inr ((cancel_epi e).1 (by rw [he, Category.comp_id]))

end Preadditive

end UnitComponent

section Family

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a semisimple locally finite category the unit object has finitely many components: there
is a finite family of components, with pairwise orthogonal idempotents of sum the identity,
and the idempotent of every component is one of theirs. -/
theorem exists_fin_unitComponent [AdmitsLocallyFinite k C] [HasSimpleBiproducts C] :
    ∃ (n : ℕ) (c : Fin n → UnitComponent C),
      (∀ a b, a ≠ b → (c a).idem ≫ (c b).idem = 0) ∧ ∑ a, (c a).idem = 𝟙 (𝟙_ C) ∧
        ∀ d : UnitComponent C, ∃ a, (c a).idem = d.idem := by
  classical
  let := AdmitsLocallyFinite.toAbelian k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose (𝟙_ C)
  have hιπ : ∀ a, b.ι a ≫ b.π a = 𝟙 (S a) := fun a => by simp
  have hιπ0 : ∀ a a', a ≠ a' → b.ι a ≫ b.π a' = 0 := fun a a' haa' => by
    have h := b.ι_π a a'
    rwa [dite_eq_right haa'] at h
  -- the idempotents of the decomposition
  let P : Fin n → (𝟙_ C ⟶ 𝟙_ C) := fun a => e.hom ≫ b.π a ≫ b.ι a ≫ e.inv
  have hPP : ∀ a, P a ≫ P a = P a := fun a => by
    simp only [P, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hιπ a)]
  have hP0 : ∀ a a', a ≠ a' → P a ≫ P a' = 0 := fun a a' haa' => by
    simp only [P, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hιπ0 a a' haa'), zero_comp, comp_zero, comp_zero]
  have hsum : ∑ a, P a = 𝟙 (𝟙_ C) := by
    have h := IsBilimit.total hb
    calc ∑ a, P a = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv := by
          simp only [P, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 (𝟙_ C) := by rw [h, Category.id_comp, Iso.hom_inv_id]
  have hcomp : ∀ a, (b.ι a ≫ e.inv) ≫ (e.hom ≫ b.π a) = 𝟙 (S a) := fun a => by
    rw [Category.assoc, Iso.inv_hom_id_assoc, hιπ a]
  have hPne : ∀ a, P a ≠ 0 := fun a h0 => by
    have h1 : (b.ι a ≫ e.inv) ≫ P a ≫ (e.hom ≫ b.π a) = 0 := by rw [h0, zero_comp, comp_zero]
    simp only [P, Category.assoc, Iso.inv_hom_id_assoc, hιπ a, Category.comp_id] at h1
    exact id_nonzero (S a) h1
  -- each of them is primitive
  have hprim : ∀ a (x y : 𝟙_ C ⟶ 𝟙_ C), x ≫ x = x → y ≫ y = y → x ≫ y = 0 → y ≫ x = 0 →
      x + y = P a → x = 0 ∨ y = 0 := by
    intro a x y hx hy hxy hyx hsumxy
    have hxP : x ≫ P a = x := by rw [← hsumxy, Preadditive.comp_add, hx, hxy, add_zero]
    have hPx : P a ≫ x = x := by rw [← hsumxy, Preadditive.add_comp, hx, hyx, add_zero]
    have hyP : y ≫ P a = y := by rw [← hsumxy, Preadditive.comp_add, hy, hyx, zero_add]
    have hPy : P a ≫ y = y := by rw [← hsumxy, Preadditive.add_comp, hy, hxy, zero_add]
    -- the endomorphisms of the simple summand cut out by `x` and `y`
    set X' : S a ⟶ S a := (b.ι a ≫ e.inv) ≫ x ≫ (e.hom ≫ b.π a) with hX'
    have hback : ∀ z : 𝟙_ C ⟶ 𝟙_ C, P a ≫ z ≫ P a =
        (e.hom ≫ b.π a) ≫ ((b.ι a ≫ e.inv) ≫ z ≫ (e.hom ≫ b.π a)) ≫ (b.ι a ≫ e.inv) := by
      intro z
      simp only [P, Category.assoc]
    have hX'X' : X' ≫ X' = X' := by
      have h1 : X' ≫ X' = (b.ι a ≫ e.inv) ≫ (x ≫ P a ≫ x) ≫ (e.hom ≫ b.π a) := by
        simp only [hX', P, Category.assoc]
      rw [h1, hPx, hx]
    rcases UnitComponent.eq_zero_or_eq_id_of_simple X' hX'X' with h0 | h1
    · left
      have h2 := hback x
      rw [hxP, hPx, ← hX', h0, zero_comp, comp_zero] at h2
      exact h2
    · right
      have hY' : (b.ι a ≫ e.inv) ≫ y ≫ (e.hom ≫ b.π a) = 0 := by
        have h3 : (b.ι a ≫ e.inv) ≫ (x + y) ≫ (e.hom ≫ b.π a) = 𝟙 (S a) := by
          rw [hsumxy]
          simp only [P, Category.assoc, Iso.inv_hom_id_assoc, hιπ a, Category.comp_id]
        rw [Preadditive.add_comp, Preadditive.comp_add, ← hX', h1] at h3
        exact (add_eq_left (a := 𝟙 (S a))).1 h3
      have h2 := hback y
      rw [hyP, hPy, hY', zero_comp, comp_zero] at h2
      exact h2
  -- the components
  let c : Fin n → UnitComponent C := fun a =>
    { idem := P a
      idem_comp_idem := hPP a
      idem_ne_zero := hPne a
      eq_zero_or_eq_zero := hprim a
      obj := S a
      π := e.hom ≫ b.π a
      ι := b.ι a ≫ e.inv
      epi_π := (IsSplitEpi.mk' ⟨b.ι a ≫ e.inv, hcomp a⟩).epi
      mono_ι := (IsSplitMono.mk' ⟨e.hom ≫ b.π a, hcomp a⟩).mono
      π_comp_ι := by simp only [P, Category.assoc] }
  refine ⟨n, c, fun a a' haa' => hP0 a a' haa', hsum, fun d => ?_⟩
  -- every component is one of them
  have hex : ∃ a, d.idem ≫ P a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply d.idem_ne_zero
    calc d.idem = d.idem ≫ ∑ a, P a := by rw [hsum, Category.comp_id]
      _ = 0 := by rw [Preadditive.comp_sum]; exact Finset.sum_eq_zero fun a _ => hall a
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  have h1 : d.idem ≫ P a = d.idem :=
    (d.idem_comp_eq_zero_or_eq (P a) (hPP a)).resolve_left ha
  have h2 : P a ≫ d.idem = P a := by
    rcases (c a).idem_comp_eq_zero_or_eq d.idem d.idem_comp_idem with h | h
    · exact absurd ((unit_end_comm _ _).trans h) ha
    · exact h
  exact (h2.symm.trans ((unit_end_comm _ _).trans h1))

end Family

end CatLib.TensorCategory
