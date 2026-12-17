/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:57:24 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.CycleTrace

/-! # The first missing color

At parameter n the all-distinct orbit on n+1 vertices pairs to zero
against every functional. Extending it to a longer row still gives a
discrete coefficient of one, detected by the long cycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k} {X Y : Row t}

theorem output_empty_iff (P : Setoid (empty t ⊕ Y)) : output P = ⊥ ↔ P = ⊥ := by
  refine ⟨fun h => le_antisymm ?_ bot_le, fun e => by
    subst P
    exact Setoid.ext fun i j => Sum.inr.injEq i j |>.to_iff⟩
  rintro (a|i) (b|j) r
  · exact Empty.elim a
  · exact Empty.elim a
  · exact Empty.elim b
  · have e : (output P).r i j := r
    rw [h] at e
    exact congrArg Sum.inr (show i = j from e)

theorem cycle_from_empty (σ : Equiv.Perm Y) (f : empty t ⟶ Y) :
    f ≫ testCycle σ = coeff ⊥ f • (independent Y ≫ distinct Y) := by
  induction f using hom_induction with
  | zero => simp
  | add a b ha hb => rw [Preadditive.add_comp, ha, hb, map_add, add_smul]
  | smul r a ha => rw [Linear.smul_comp, ha, map_smul, smul_eq_mul, mul_smul]
  | basis P =>
    rw [coeff_diagram, testCycle, ← Category.assoc]
    by_cases h : P = ⊥
    · subst P
      rw [ite_eq_left rfl, one_smul, ← independent, independent_relabel]
    · rw [ite_eq_right h, zero_smul, relabel, diagram_comp, Linear.smul_comp,
        comp_distinct_zero _ (fun e => h ((output_empty_iff P).mp (output_rotate P σ e))),
        smul_zero]

theorem coeff_independent_distinct (Y : Row t) :
    coeff ⊥ (independent Y ≫ distinct Y) = 1 := by
  rw [coeff_distinct _ ((output_empty_iff _).mpr rfl), independent, coeff_diagram, ite_eq_left rfl]

/-- Wire the old outputs into a larger row. -/
def wire {A B : Type} (e : A ↪ B) : Setoid (A ⊕ B) := Setoid.ker (Sum.elim e id)

theorem wire_bot {A B : Type} (e : A ↪ B) :
    loops (⊥ : Setoid (Empty ⊕ A)) (wire e) = 0 ∧
      compose (⊥ : Setoid (Empty ⊕ A)) (wire e) = ⊥ := by
  let P : Setoid (Empty ⊕ A) := ⊥
  have surj : Function.Surjective (boundary P (wire e)) := by
    intro a
    induction a using Quot.inductionOn with
    | _ u =>
      cases u with
      | inl i => exact ⟨i, rfl⟩
      | inr i => exact ⟨.inr (e i), Quot.sound (.right (.inr (e i)) (.inl i) rfl)⟩
  constructor
  · let : IsEmpty (Interior (boundary P (wire e))) := ⟨fun x => x.2 (surj x.1)⟩
    change Nat.card (Interior (boundary P (wire e))) = 0
    simp
  · have h := respects_comp P (wire e) Empty.elim e (id : B → B)
      (fun _ _ r => congrArg _ r) (fun _ _ r => r)
    refine le_antisymm ?_ bot_le
    rintro (a|i) (b|j) r
    · exact Empty.elim a
    · exact Empty.elim a
    · exact Empty.elim b
    · exact congrArg Sum.inr (show i = j from h _ _ r)

theorem wire_detects_bot {A B : Type} (e : A ↪ B) (P : Setoid (Empty ⊕ A))
    (h : compose P (wire e) = ⊥) : P = ⊥ := by
  apply le_antisymm _ bot_le
  rintro (a|i) (b|j) r
  · exact Empty.elim a
  · exact Empty.elim a
  · exact Empty.elim b
  · have f : (compose P (wire e)).r (.inr (e i)) (.inr (e j)) :=
      (Quot.sound (.right (.inr (e i)) (.inl i) rfl)).trans
        ((Quot.sound (.left (.inr i) (.inr j) r)).trans
          (Quot.sound (.right (.inl j) (.inr (e j)) rfl)))
    rw [h] at f
    exact congrArg Sum.inr (e.injective (Sum.inr.inj f))

theorem coeff_wire (e : X ↪ Y) (f : empty t ⟶ X) :
    coeff ⊥ (f ≫ diagram (wire e)) = coeff ⊥ f := by
  induction f using hom_induction with
  | zero => simp
  | add a b ha hb => rw [Preadditive.add_comp, map_add, ha, hb, map_add]
  | smul r a ha => rw [Linear.smul_comp, map_smul, ha, map_smul]
  | basis P =>
    rw [diagram_comp, map_smul, coeff_diagram, coeff_diagram]
    by_cases h : P = ⊥
    · subst P
      rw [(wire_bot e).1, (wire_bot e).2, pow_zero, one_smul, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun r => h (wire_detects_bot e P r)), ite_eq_right h, smul_zero]

theorem discrete_coeff (f : empty t ⟶ X) :
    coeff ⊥ f = pattern k (empty t ⊕ X) f ⊥ := by
  induction f using hom_induction with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, Pi.add_apply]
  | smul r a ha => rw [map_smul, ha, map_smul, Pi.smul_apply]
  | basis P =>
    rw [coeff_diagram]
    simp [pattern, diagram, Finsupp.linearCombination_single]

/-- At every row length greater than n the discrete orbit is invisible
to all maps back to the tensor unit. -/
theorem discrete_pairing (n : ℕ) (D : Row (n:k)) (long : n < Fintype.card D)
    (f : D ⟶ empty (n:k)) :
    (orbit k (⊥ : Setoid (empty (n:k) ⊕ D)) : empty (n:k) ⟶ D) ≫ f = 0 := by
  let P : Setoid (empty (n:k) ⊕ D) := ⊥
  let a (i : D) : Quotient P := Quotient.mk P (.inr i)
  have inj : Function.Injective a := fun i j e =>
    Sum.inr.inj (show (Sum.inr i : empty (n:k) ⊕ D) = Sum.inr j from Quotient.exact e)
  have lt : n < Nat.card (Quotient P) :=
    lt_of_lt_of_le (by rwa [Nat.card_eq_fintype_card]) (Nat.card_le_card_of_injective a inj)
  change glue (n:k) (orbit k P) f = (0 : Diagrams k (empty (n:k)) (empty (n:k)))
  apply evaluate_injective k n (by simp [empty])
  rw [evaluate_glue, (orbit_killed_iff k n P).mpr lt, Matrix.zero_mul, map_zero]

end CatLib.PartitionDiagram
