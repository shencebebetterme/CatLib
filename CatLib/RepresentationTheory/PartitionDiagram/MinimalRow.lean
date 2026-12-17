/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:29:50 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.TopPart
public import CatLib.CategoryTheory.Linear.LocalEndomorphisms

/-! # Minimal row presentations

At every parameter, including exceptional ones, an indecomposable
occurs as a summand of a single row. Its projector on a row of minimal
length has nonzero image in the symmetric group quotient. Indeed, a
sum of nonunits cannot be the identity of an indecomposable.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k} {V : DeligneRep t} {X : Row t}

/-- The standard row of length n. -/
def standard (t : k) (n : ℕ) : Row t := ⟨Fin n⟩

@[simp] theorem card_standard (t : k) (n : ℕ) : Fintype.card (standard t n) = n :=
  Fintype.card_fin n

theorem single_row (i : Indecomposable V) :
    ∃ X : Row t, Nonempty (Retract V ((rows t).obj X)) := by
  let e := Mat_.additiveObjIsoBiproduct (toKaroubi (Mat_ (Row t))) V.X
  obtain ⟨j,h⟩ := retract_of_sum k _ i (V.retract.trans e.retract)
  exact ⟨V.X.X j,h⟩

def MinimalAt (V : DeligneRep t) (X : Row t) : Prop :=
  ∀ Y : Row t, Fintype.card Y < Fintype.card X → IsEmpty (Retract V ((rows t).obj Y))

theorem minimal_row (i : Indecomposable V) :
    ∃ n, Nonempty (Retract V ((rows t).obj (standard t n))) ∧ MinimalAt V (standard t n) := by
  let P (n : ℕ) := Nonempty (Retract V ((rows t).obj (standard t n)))
  have to_std (X : Row t) (r : Retract V ((rows t).obj X)) : P (Fintype.card X) := by
    let e : X ≅ standard t (Fintype.card X) := relabelIso (Fintype.equivFin X)
    exact ⟨r.trans ((rows t).mapIso e).retract⟩
  obtain ⟨X,⟨r⟩⟩ := single_row i
  have h : ∃ n, P n := ⟨_,to_std X r⟩
  refine ⟨Nat.find h,Nat.find_spec h,fun Y lt => ⟨fun a => ?_⟩⟩
  rw [card_standard] at lt
  exact lt.not_ge (Nat.find_min' h (to_std Y a))

/-- After subtracting the permutation terms, the component on a minimal
summand belongs to the maximal ideal of its local endomorphism ring. -/
theorem lower_nonunit (i : Indecomposable V) (m : MinimalAt V X)
    (r : Retract V ((rows t).obj X)) (f : X ⟶ X) (c : k) :
    ¬ IsUnit (End.of (c • (r.i ≫ ((rows t).map f - permMap X (topPart f)) ≫ r.r))) := by
  have := local_end_of_indecomposable k i
  induction f using hom_induction generalizing c with
  | zero =>
    rw [Functor.map_zero, map_zero, map_zero, sub_zero, zero_comp, comp_zero, smul_zero]
    exact not_isUnit_zero
  | add f g a b =>
    rw [Functor.map_add, map_add, map_add, add_sub_add_comm, Preadditive.add_comp,
      Preadditive.comp_add, smul_add]
    exact fun h => (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (a := End.of (c • (r.i ≫ ((rows t).map f - permMap X (topPart f)) ≫ r.r)))
      (b := End.of (c • (r.i ≫ ((rows t).map g - permMap X (topPart g)) ≫ r.r))) h).elim
        (a c) (b c)
  | smul a g ih =>
    rw [Functor.map_smul, map_smul, map_smul, ← smul_sub, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    exact ih _
  | basis P =>
    by_cases p : P ∈ Set.range graph
    · obtain ⟨σ,rfl⟩ := p
      change ¬ IsUnit (End.of (c • (r.i ≫ ((rows t).map (relabel σ) -
        permMap X (topPart (relabel σ))) ≫ r.r)))
      rw [topPart_relabel, permMap_of, sub_self, zero_comp, comp_zero, smul_zero]
      exact not_isUnit_zero
    · rcases factor_diagram P with ⟨σ,e⟩ | ⟨Y,a,b,lt,h⟩
      · exact (p ⟨σ,e.symm⟩).elim
      rw [topPart_zero _ p, map_zero, sub_zero, h, Functor.map_comp, Category.assoc,
        ← Category.assoc r.i, ← Linear.smul_comp]
      intro u
      let l := c • (r.i ≫ (rows t).map a)
      let q := (rows t).map b ≫ r.r
      have : IsIso (l ≫ q) := (isUnit_iff_isIso (End.of (l ≫ q))).mp u
      exact (m Y lt).false (retractOfComposite l q)

theorem symbol_ne_zero (i : Indecomposable V) (m : MinimalAt V X)
    (r : Retract V ((rows t).obj X)) : symbol X (r.r ≫ r.i) ≠ 0 := by
  obtain ⟨f,h⟩ := (rows t).map_surjective (r.r ≫ r.i)
  rw [← h, symbol_map]
  intro z
  have bad := lower_nonunit i m r f 1
  rw [z, map_zero, sub_zero, h, Category.assoc, r.retract, Category.comp_id, r.retract,
    one_smul] at bad
  exact bad isUnit_one

theorem minimal_of_symbol_ne_zero (r : Retract V ((rows t).obj X))
    (ne : symbol X (r.r ≫ r.i) ≠ 0) : MinimalAt V X := by
  intro Y lt
  refine ⟨fun s => ne ?_⟩
  have e := symbol_short lt (r.r ≫ s.i) (s.r ≫ r.i)
  rwa [Category.assoc, s.retract_assoc] at e

end CatLib.PartitionDiagram
