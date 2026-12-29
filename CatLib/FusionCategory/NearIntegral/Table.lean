/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:58:31 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.NearIntegral.Fibonacci
public import CatLib.FusionCategory.NearIntegral.NegativeCharacter

/-!
# A near-integral obstruction on a numbered fusion table

A table in which the ordinary labels are tensor closed is near integral
at the remaining label. The ordinary mass is a sum of squares of entries
of the multiplication table. If the exceptional multiplicity is at least
this mass, a braiding forces the Fibonacci case.
-/

@[expose] public section
namespace CatLib.FusionTable.Laws
open CategoryTheory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}
    (l : t.Laws u d) {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin n ≃ SimpleClass C) (h : categoryTable ℂ e = t)
    (a : Fin n) (hu : u ≠ a) (closed : ∀ i j, i ≠ a → j ≠ a → t i j a = 0)
include l h hu closed

/-- Tensor closure on the other labels gives the requisite subcategory. -/
theorem nearIntegralAt : IsNearIntegralAt ℂ (e a) := by
  have unit := (l.simple_labels ℂ e h).1
  refine ⟨ClosedSimpleClasses.ofTensorClosed ℂ (fun i => i ≠ e a)
    (by rw [← unit]; exact e.injective.ne hu) ?_,fun _ => Iff.rfl⟩
  rintro i j k hi hj hn rfl
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  apply hn
  change categoryTable ℂ e i j a = 0
  rw [h]
  exact closed i j (fun x => hi (congrArg e x)) (fun x => hj (congrArg e x))

variable (large : (∑ i ∈ univ.erase a, t i a a ^ 2) ≤ t a a a)
include large

/-- The weak integrality test evaluated entirely on the numbered table. -/
theorem not_weaklyIntegral_of_nearIntegral :
    ¬ IsWeaklyIntegralFusion (C := C) ℂ := by
  let := Fintype.ofEquiv _ e
  intro iw
  have lt := (l.nearIntegralAt e h a hu closed).weak_kappa_lt iw
  let f (i : SimpleClass C) := (fusionMultiplicity ℂ i.rep (e a).rep (e a).rep : ℤ)
  have rule (i : Fin n) : f (e i) = (t i a a : ℤ) := by
    change (categoryTable ℂ e i a a : ℤ) = _
    rw [h]
  change f (e a) < ∑ i ∈ univ.erase (e a), f i ^ 2 at lt
  have eq : ∑ i ∈ univ.erase (e a), f i ^ 2 = ∑ i ∈ univ.erase a, f (e i) ^ 2 := by
    apply add_right_cancel (b := f (e a)^2)
    rw [sum_erase_add _ _ (mem_univ (e a)),sum_erase_add _ _ (mem_univ a)]
    exact (e.sum_comp (fun i => f i ^ 2)).symm
  rw [eq] at lt
  simp_rw [rule] at lt
  exact lt.not_ge (by exact_mod_cast large)

/-- No realization of this table in any universes can carry a braiding
unless there are exactly two simple classes. -/
theorem no_braiding_of_nearIntegral (rank : n ≠ 2) : IsEmpty (BraidedCategory C) := by
  constructor
  intro b
  let := BraidedFusionCategory.ofExisting ℂ C
  let := Fintype.ofEquiv _ e
  have card := (l.nearIntegralAt e h a hu closed).irrational_rank
    (l.not_weaklyIntegral_of_nearIntegral e h a hu closed large)
  rw [← Fintype.card_congr e,Fintype.card_fin] at card
  exact rank card

end CatLib.FusionTable.Laws
