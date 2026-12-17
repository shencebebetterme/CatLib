/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:09:48 +08:00
-/
module

public import CatLib.RepresentationTheory.RectangularSymmetrizer

/-! # Simplicity of rectangular Specht modules

A nonzero element of a semisimple algebra whose two-sided sandwiches
span only a line generates a simple left ideal. This avoids the hook
length formula, even when normalizing the Young symmetrizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open Equiv
open scoped MonoidAlgebra

variable {A : Type*} [Ring A] [IsSemisimpleRing A]

private lemma regular (x : A) : ∃ a, x * a * x = x := by
  obtain ⟨p,hp,h⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (show p ∈ Ideal.span {x} by
    rw [h]; exact Ideal.subset_span (Set.mem_singleton p))
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (show x ∈ Ideal.span {p} by
    rw [← h]; exact Ideal.subset_span (Set.mem_singleton x))
  exact ⟨a, by rw [mul_assoc, ha, ← hb, mul_assoc, hp.eq]⟩

/-- In a semisimple algebra the sandwich criterion gives a simple left ideal. -/
theorem simple_span_of_sandwich {k : Type*} [Field k] [Algebra k A] {e : A}
    (hne : e ≠ 0) (h : ∀ a, ∃ c : k, e * a * e = c • e) :
    IsSimpleModule A (Ideal.span {e} : Ideal A) := by
  let I : Ideal A := Ideal.span {e}
  have mem : e ∈ I := Ideal.subset_span (Set.mem_singleton e)
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨⟨⟨⟨e,mem⟩,0, fun hz => hne (congrArg Subtype.val hz)⟩⟩, ?_⟩
  intro z hn w
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp z.property
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp w.property
  obtain ⟨v,hv⟩ := regular z.val
  obtain ⟨d,hd⟩ := h (v * u)
  rw [mul_assoc, mul_assoc, hu] at hd
  have nd : d ≠ 0 := by
    intro he
    rw [he,zero_smul] at hd
    apply hn
    apply Subtype.ext
    change z.val = 0
    calc
      z.val = u * (e * (v * z.val)) := by rw [← mul_assoc, hu, ← mul_assoc, hv]
      _ = 0 := by rw [hd,mul_zero]
  refine ⟨b * (algebraMap k A d⁻¹ * (e * v)), Subtype.ext ?_⟩
  change b * (algebraMap k A d⁻¹ * (e * v)) * z.val = w.val
  rw [mul_assoc, mul_assoc, mul_assoc, hd, ← Algebra.smul_def, inv_smul_smul₀ nd, hb]

variable (k : Type*) [Field k] (m n : ℕ)
local notation "G" => Perm (Box m n)

/-- Specht's left ideal for the rectangular partition with `m` parts of size `n`. -/
def specht : Ideal k[G] := Ideal.span {young k m n}

theorem young_mem : young k m n ∈ specht k m n :=
  Ideal.subset_span (Set.mem_singleton _)

variable [CharZero k]

/-- The nonzero square of the Young symmetrizer is proportional to it. -/
theorem normalize : ∃ c : k, c • (young k m n * young k m n) = young k m n := by
  let : NeZero (Nat.card (G) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨a,ha⟩ := regular (young k m n)
  obtain ⟨c,hc⟩ := sandwich_linear k m n a
  exact ⟨c, hc.symm.trans ha⟩

/-- The rectangular Specht module is irreducible. -/
instance specht_simple : IsSimpleModule k[G] (specht k m n) := by
  let : NeZero (Nat.card (G) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  refine simple_span_of_sandwich (k := k) (young_ne_zero k m n) fun a => ?_
  obtain ⟨c,hc⟩ := normalize k m n
  have hn : c ≠ 0 := fun h => young_ne_zero k m n (by rw [← hc,h,zero_smul])
  obtain ⟨d,hd⟩ := sandwich_linear k m n a
  exact ⟨d * c⁻¹, by rw [hd, mul_smul, (inv_smul_eq_iff₀ hn).mpr hc.symm]⟩

end CatLib.RectangularTableau
