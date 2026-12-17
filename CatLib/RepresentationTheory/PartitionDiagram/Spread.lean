/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:32 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Isolated
public import CatLib.RepresentationTheory.PartitionDiagram.Tensor

/-! # Adding isolated output vertices -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {A : Type} (R : Type)

/-- Keep the input partition and give each output vertex its own block. -/
def spread (P : Setoid (A ⊕ Empty)) : Setoid (A ⊕ R) :=
  Setoid.ker (Sum.elim (Sum.inl ∘ Quotient.mk P ∘ Sum.inl) (Sum.inr : R → Quotient P ⊕ R))

@[simp] theorem spread_left (P : Setoid (A ⊕ Empty)) (a b : A) :
    (spread R P).r (.inl a) (.inl b) ↔ P.r (.inl a) (.inl b) := by
  change (Sum.inl (Quotient.mk P (.inl a)) : Quotient P ⊕ R) = Sum.inl (Quotient.mk P (.inl b)) ↔ _
  rw [Sum.inl.injEq, Quotient.eq]

@[simp] theorem spread_output (P : Setoid (A ⊕ Empty)) : output (spread R P) = ⊥ := by
  ext i j
  change (Sum.inr i : Quotient P ⊕ R) = Sum.inr j ↔ i = j
  exact Sum.inr.injEq _ _ |>.to_iff

theorem spread_injective : Function.Injective (spread (A := A) R) := by
  intro P Q e
  apply Setoid.ext
  rintro (a|a) (b|b)
  · rw [← spread_left R P, ← spread_left R Q, e]
  all_goals contradiction

variable {R}

theorem mem_range_spread (P : Setoid (A ⊕ R)) (h : ∀ i, Isolated P i) :
    P ∈ Set.range (spread R) := by
  let Q := P.comap (Sum.elim Sum.inl (Empty.elim : Empty → A ⊕ R))
  refine ⟨Q, Setoid.ext ?_⟩
  rintro (a|i) (b|j)
  · rw [spread_left]; rfl
  · constructor
    · exact fun e => (Sum.inl_ne_inr e).elim
    · intro e
      have eq : False = (j = j) := h j _ _ e
      exact (eq.mpr rfl).elim
  · constructor
    · exact fun e => (Sum.inr_ne_inl e).elim
    · intro e
      have eq : (i = i) = False := h i _ _ e
      exact (eq.mp rfl).elim
  · change (Sum.inr i : Quotient Q ⊕ R) = Sum.inr j ↔ _
    refine ⟨fun e => Sum.inr.inj e ▸ P.refl _, fun e => ?_⟩
    have eq : (i = j) = (j = j) := h j _ _ e
    exact congrArg Sum.inr (eq.mpr rfl)

theorem matrix_spread (P : Setoid (A ⊕ Empty)) {n : ℕ} (x : A → Fin n) (y : R → Fin n) :
    matrix _ ℕ (spread R P) x y = matrix _ ℕ P x Empty.elim := by
  have iff : Respects (spread R P) (Sum.elim x y) ↔ Respects P (Sum.elim x Empty.elim) := by
    constructor
    · intro h
      rintro (a|a) (b|b) e
      · exact h _ _ ((spread_left R P a b).mpr e)
      all_goals contradiction
    · intro h
      rintro (a|i) (b|j) e
      · exact h _ _ ((spread_left R P a b).mp e)
      · exact (Sum.inl_ne_inr e).elim
      · exact (Sum.inr_ne_inl e).elim
      · exact congrArg y (Sum.inr.inj e)
  simp only [matrix, iff]

variable {k : Type*} [Field k] {t : k} {X Y : Row t}

/-- The empty row with an arbitrary number of independent output vertices. -/
def independent (Y : Row t) : empty t ⟶ Y := diagram ⊥

theorem diagram_spread (Y : Row t) (P : Setoid (X ⊕ Empty)) :
    diagram (X := X) (Y := Y) (spread Y P) = diagram P ≫ independent Y := by
  have gl : loops P (⊥ : Setoid (Empty ⊕ Y)) = 0 ∧
      compose P (⊥ : Setoid (Empty ⊕ Y)) = spread Y P := by
    apply detect
    intro n
    have prod : weighted n 0 P * weighted n 0 (⊥ : Setoid (Empty ⊕ Y)) =
        weighted n 0 (spread Y P) := by
      ext x y
      have hb (z : Empty → Fin n) : matrix _ ℕ (⊥ : Setoid (Empty ⊕ Y)) z y = 1 :=
        ite_eq_left (fun _ _ h => congrArg _ h)
      simp only [weighted, pow_zero, one_smul, Matrix.mul_apply, matrix_spread, hb, mul_one]
      rw [Fintype.sum_unique, Subsingleton.elim (default : Empty → Fin n) Empty.elim]
    simpa only [weighted_mul, zero_add] using prod
  rw [independent, diagram_comp, gl.1, gl.2, pow_zero, one_smul]

theorem coeff_independent (Y : Row t) (P : Setoid (X ⊕ Empty)) (f : X ⟶ empty t) :
    coeff (spread Y P) (f ≫ independent Y) = coeff P f := by
  induction f using hom_induction with
  | zero => simp
  | add a b ha hb => rw [Preadditive.add_comp, map_add, ha, hb, map_add]
  | smul r a ha => rw [Linear.smul_comp, map_smul, ha, map_smul]
  | basis Q => rw [← diagram_spread, coeff_diagram, coeff_diagram, (spread_injective Y).eq_iff]

theorem independent_relabel (σ : Equiv.Perm Y) :
    independent Y ≫ relabel σ = independent Y := by
  have h : diagram (X := empty t) (Y := Y) ⊥ ≫ relabel σ =
      relabel (Equiv.refl (empty t)) ≫ diagram ⊥ := by
    apply diagram_natural
    intro n x y
    have hb (u : empty t → Fin n) (v : Y → Fin n) :
        matrix _ ℕ (⊥ : Setoid (empty t ⊕ Y)) u v = 1 :=
      ite_eq_left (fun _ _ r => congrArg _ r)
    rw [hb,hb]
  simpa only [independent, relabel_refl, Category.id_comp] using h

end CatLib.PartitionDiagram
