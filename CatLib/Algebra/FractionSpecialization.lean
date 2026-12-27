/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:00:29 +08:00
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Ring

/-! # Specializing elements of a fraction field

The specialization of a fraction is defined whenever one presentation
has denominator nonzero under the proposed evaluation. This lets a
rational expression in several parameters specialize even when no ring
homomorphism on the entire fraction field exists.
-/

@[expose] public section
namespace CatLib

variable {R K k : Type*} [CommRing R] [Field K] [Algebra R K]
  [Field k] (φ : R →+* k)

/-- A fraction admits a representative evaluating to a given scalar. -/
def FractionSpecializes (x : K) (y : k) : Prop :=
  ∃ a b : R, φ b ≠ 0 ∧ x * algebraMap R K b = algebraMap R K a ∧ y * φ b = φ a

namespace FractionSpecializes
variable {x z : K} {y w : k}

theorem of_base (a : R) : FractionSpecializes φ (algebraMap R K a) (φ a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

theorem zero : FractionSpecializes φ (0 : K) 0 := by
  simpa using (of_base (K := K) φ 0)

theorem one : FractionSpecializes φ (1 : K) 1 := by
  simpa using (of_base (K := K) φ 1)

variable {φ}

theorem add (h : FractionSpecializes φ x y) (h' : FractionSpecializes φ z w) :
    FractionSpecializes φ (x + z) (y + w) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hz,hw⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · simp only [map_mul,map_add,← hx,← hz]; ring
  · simp only [map_mul,map_add,← hy,← hw]; ring

theorem neg (h : FractionSpecializes φ x y) : FractionSpecializes φ (-x) (-y) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  exact ⟨-a,b,hb,by rw [neg_mul,hx,map_neg],by rw [neg_mul,hy,map_neg]⟩

theorem sub (h : FractionSpecializes φ x y) (h' : FractionSpecializes φ z w) :
    FractionSpecializes φ (x - z) (y - w) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : FractionSpecializes φ x y) (h' : FractionSpecializes φ z w) :
    FractionSpecializes φ (x * z) (y * w) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hz,hw⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · simp only [map_mul,← hx,← hz]; ring
  · simp only [map_mul,← hy,← hw]; ring

variable [IsFractionRing R K]
theorem inv (h : FractionSpecializes φ x y) (hy : y ≠ 0) :
    FractionSpecializes φ x⁻¹ y⁻¹ := by
  obtain ⟨a,b,hb,hx,hy'⟩ := h
  have ha : φ a ≠ 0 := hy' ▸ mul_ne_zero hy hb
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul, ← map_zero (algebraMap R K)] at hx
    exact ha (by rw [← IsFractionRing.injective R K hx, map_zero])
  exact ⟨b,a,ha,by rw [← hx,inv_mul_cancel_left₀ h0],by rw [← hy',inv_mul_cancel_left₀ hy]⟩

theorem div (h : FractionSpecializes φ x y) (h' : FractionSpecializes φ z w) (hw : w ≠ 0) :
    FractionSpecializes φ (x/z) (y/w) := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hw)

omit [IsFractionRing R K] in
theorem sum {ι : Type*} (s : Finset ι) {f : ι → K} {g : ι → k}
    (h : ∀ i ∈ s, FractionSpecializes φ (f i) (g i)) :
    FractionSpecializes φ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (K := K) φ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eq_of_base {r : R} (h : FractionSpecializes φ (algebraMap R K r) y) :
    y = φ r := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  rw [← map_mul] at hx
  exact mul_right_cancel₀ hb (by rw [hy, ← map_mul, IsFractionRing.injective R K hx])

end FractionSpecializes
end CatLib
