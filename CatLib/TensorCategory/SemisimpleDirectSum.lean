/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Semisimple objects as finite direct sums of simple objects.
-/
public import CatLib.TensorCategory.SimpleBicone
public import CatLib.TensorCategory.Existence

@[expose] public section
open CatLib
/-! # Semisimple objects and finite direct sums of simple objects -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- If `X` is a biproduct of `Y` and `Z` (in the form of a binary bicone that is a bilimit)
and `Y`, `Z` are semisimple, then `X` is semisimple: the two families of simple summands,
taken together, have `X` as direct sum. -/
theorem _root_.CatLib.HasSimpleBiproduct.of_binaryBicone [Preadditive C] {Y Z : C}
    (c : BinaryBicone Y Z) (hc : c.IsBilimit) (hY : HasSimpleBiproduct Y)
    (hZ : HasSimpleBiproduct Z) : HasSimpleBiproduct c.pt :=
  exists_bicone_of_binaryBicone (fun S => Simple S) c hc hY hZ

/-- A semisimple object that is not a zero object has a simple direct summand: a simple
object `S` with morphisms `i : S ⟶ X` and `p : X ⟶ S` such that `i ≫ p = 𝟙 S`. -/
theorem _root_.CatLib.HasSimpleBiproduct.exists_simple_retract [HasZeroMorphisms C] {X : C}
    (h : HasSimpleBiproduct X) (hX : ¬ IsZero X) :
    ∃ (S : C) (_ : Simple S) (i : S ⟶ X) (p : X ⟶ S), i ≫ p = 𝟙 S := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  rcases n with _ | n
  · refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) hX
    have h0 : 𝟙 b.pt = 0 := hb.isColimit.hom_ext fun ⟨i⟩ => i.elim0
    rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, comp_zero, zero_comp]
  · exact ⟨S 0, hS 0, b.ι 0 ≫ e.inv, e.hom ≫ b.π 0, by simp⟩

end CatLib.TensorCategory
