/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:50:06 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Relabeling
public import CatLib.RepresentationTheory.PartitionDiagram.OrbitBasis

/-! # Separating the colors in a row

For each equality constraint on the output row, the corresponding diagonal
diagram tests that constraint. Multiplying the complementary tests leaves
exactly the colorings with pairwise distinct entries. We need its action
on the ordinary diagram basis even at singular parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical

variable {A R K : Type}

/-- The partition induced on the output row. -/
def output (P : Setoid (A ⊕ R)) : Setoid R := P.comap Sum.inr

/-- The identity wires with the additional identifications in `S`. -/
def diagonal (S : Setoid R) : Setoid (R ⊕ R) := S.comap (Sum.elim id id)

theorem respects_diagonal (S : Setoid R) (x y : R → K) :
    Respects (diagonal S) (Sum.elim x y) ↔ x = y ∧ Respects S y := by
  constructor
  · intro h
    exact ⟨funext fun i => h (.inl i) (.inr i) (S.refl i),
      fun i j r => h (.inr i) (.inr j) r⟩
  · rintro ⟨rfl,h⟩
    intro i j
    cases i <;> cases j <;> exact h _ _

theorem output_comp_diagonal (P : Setoid (A ⊕ R)) (S : Setoid R) :
    S ≤ output (compose P (diagonal S)) ∧
    output P ≤ output (compose P (diagonal S)) := by
  refine ⟨fun i j h => Quot.sound (.right (.inr i) (.inr j) h), ?_⟩
  intro i j h
  change boundary P (diagonal S) (.inr i) = boundary P (diagonal S) (.inr j)
  exact (Quot.sound (.right (.inr i) (.inl i) (S.refl i))).trans
    ((Quot.sound (.left (.inr i) (.inr j) h)).trans
      (Quot.sound (.right (.inl j) (.inr j) (S.refl j))))

theorem comp_diagonal [Finite A] [Fintype R] (P : Setoid (A ⊕ R)) (S : Setoid R)
    (h : S ≤ output P) :
    loops P (diagonal S) = 0 ∧ compose P (diagonal S) = P := by
  apply detect
  intro n
  have eq : weighted n 0 P * weighted n 0 (diagonal S) = weighted n 0 P := by
    ext x y
    by_cases hy : Respects S y
    · simp [weighted, Matrix.mul_apply, matrix, respects_diagonal, hy]
    · have bad : ¬ Respects P (Sum.elim x y) :=
        fun r => hy fun i j v => r (.inr i) (.inr j) (h v)
      simp [weighted, Matrix.mul_apply, matrix, respects_diagonal, hy, bad]
  simpa only [weighted_mul, zero_add] using eq

variable {k : Type*} [Field k] {t : k} {X Y : Row t}

/-- Coordinate in the ordinary diagram basis. -/
def coeff (P : Setoid (X ⊕ Y)) : (X ⟶ Y) →ₗ[k] k := Finsupp.lapply P

@[simp] theorem coeff_diagram (P Q : Setoid (X ⊕ Y)) :
    coeff P (diagram Q) = if Q = P then 1 else 0 := by
  exact Finsupp.single_apply

/-- Conditions for keeping the colorings which avoid all tests in `s`. -/
structure Avoids (s : Finset (Setoid Y)) (e : Y ⟶ Y) : Prop where
  kill {X : Row t} (P : Setoid (X ⊕ Y)) (S : Setoid Y) (h : S ∈ s) (le : S ≤ output P) :
    diagram P ≫ e = 0
  keep {X : Row t} (P Q : Setoid (X ⊕ Y)) (h : output Q = ⊥) :
    coeff Q (diagram P ≫ e) = coeff Q (diagram P)

theorem exists_avoids (s : Finset (Setoid Y)) (hs : ⊥ ∉ s) :
    ∃ e : Y ⟶ Y, Avoids s e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨𝟙 Y, fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ _ => by rw [Category.comp_id]⟩
  | @insert S s _ ih =>
    rw [Finset.mem_insert, not_or] at hs
    obtain ⟨u,v⟩ := hs
    obtain ⟨e,he⟩ := ih v
    refine ⟨(𝟙 Y - diagram (diagonal S)) ≫ e, ?_, ?_⟩
    · intro X P T h le
      rcases Finset.mem_insert.mp h with rfl | h
      · obtain ⟨a,b⟩ := comp_diagonal P T le
        rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, diagram_comp, a, b,
          pow_zero, one_smul, sub_self, Limits.zero_comp]
      · rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, diagram_comp,
          Preadditive.sub_comp, Linear.smul_comp, he.kill P T h le,
          he.kill _ T h (le.trans (output_comp_diagonal P S).2), smul_zero, sub_zero]
    · intro X P Q h
      have ne : compose P (diagonal S) ≠ Q := by
        intro eq
        have le := (output_comp_diagonal P S).1
        rw [eq, h] at le
        exact u (le_antisymm bot_le le)
      rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, diagram_comp,
        Preadditive.sub_comp, Linear.smul_comp, map_sub, map_smul, he.keep _ _ h,
        he.keep _ _ h, coeff_diagram Q (compose P _), ite_eq_right ne, smul_zero, sub_zero]

def distinct (Y : Row t) : Y ⟶ Y :=
  letI := Fintype.ofFinite (Setoid Y)
  (exists_avoids (Finset.univ.erase (⊥ : Setoid Y)) (Finset.notMem_erase _ _)).choose

theorem distinct_spec (Y : Row t) :
    letI := Fintype.ofFinite (Setoid Y)
    Avoids (Finset.univ.erase ⊥) (distinct Y) := by
  let := Fintype.ofFinite (Setoid Y)
  exact (exists_avoids (Finset.univ.erase (⊥ : Setoid Y)) (Finset.notMem_erase _ _)).choose_spec

theorem comp_distinct_zero (P : Setoid (X ⊕ Y)) (h : output P ≠ ⊥) :
    diagram P ≫ distinct Y = 0 := by
  let := Fintype.ofFinite (Setoid Y)
  apply (distinct_spec Y).kill P (output P) _ le_rfl
  exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩

theorem coeff_distinct (Q : Setoid (X ⊕ Y)) (h : output Q = ⊥) (f : X ⟶ Y) :
    coeff Q (f ≫ distinct Y) = coeff Q f := by
  induction f using hom_induction with
  | zero => simp
  | add a b ha hb => rw [Preadditive.add_comp, map_add, ha, hb, map_add]
  | smul r a ha => rw [Linear.smul_comp, map_smul, ha, map_smul]
  | basis P => exact (distinct_spec Y).keep P Q h

end CatLib.PartitionDiagram
