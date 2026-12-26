/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Invertible objects of the Drinfeld centre that lie over the unit object.
-/
public import Canon.Lemmas.Center.InductionCount
public import Canon.Lemmas.TensorCat.InvertibleSimple
public import Canon.Lemmas.TensorCat.RankBound

@[expose] public section
/-! # Invertible objects of the Drinfeld centre over the unit object -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor power `g^{⊗(b + a)}` is the product of the powers `g^{⊗a}` and `g^{⊗b}`. -/
theorem nonempty_tensorPow_add_iso (g : C) (a b : ℕ) :
    Nonempty (BraidRep.tensorPow g (b + a) ≅
      BraidRep.tensorPow g a ⊗ BraidRep.tensorPow g b) := by
  induction a with
  | zero => exact ⟨(λ_ _).symm⟩
  | succ a ih =>
    obtain ⟨e⟩ := ih
    exact ⟨whiskerLeftIso g e ≪≫ (α_ _ _ _).symm⟩

/-- An object with an invertible right factor cancelled: if `X ⊗ Z ≅ Z` for an invertible
object `Z`, then `X` is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_tensor_iso {X Z : C} (hZ : IsInvertible Z) (e : X ⊗ Z ≅ Z) :
    Nonempty (X ≅ 𝟙_ C) := by
  obtain ⟨Y, _, -, hη⟩ := hZ
  exact ⟨(ρ_ X).symm ≪≫ whiskerLeftIso X (asIso (η_ Z Y)) ≪≫ (α_ X Z Y).symm ≪≫
    whiskerRightIso e Y ≪≫ (asIso (η_ Z Y)).symm⟩

end Monoidal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- An invertible object of a fusion category is simple. -/
theorem IsInvertible.simple {X : C} (hX : IsInvertible X) : Simple X := by
  have := IsFusion.simple_unit k C
  have := hX.simple_tensor_left k (𝟙_ C)
  exact Simple.of_iso (ρ_ X).symm

omit [IsAlgClosed k] in
include k in
/-- The tensor powers of an invertible object of a fusion category are invertible. -/
theorem IsInvertible.tensorPow {g : C} (hg : IsInvertible g) (n : ℕ) :
    IsInvertible (BraidRep.tensorPow g n) := by
  rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k] at hg ⊢
  induction n with
  | zero => exact FrobeniusPerron.FPdim_unit k
  | succ n ih =>
    change FPdim (g ⊗ BraidRep.tensorPow g n) = 1
    rw [FrobeniusPerron.FPdim_tensor k, hg, ih, one_mul]

include k in
/-- An invertible object of a fusion category has finite order: some positive tensor power of
it is isomorphic to the unit object. -/
theorem IsInvertible.exists_tensorPow_iso_unit {g : C} (hg : IsInvertible g) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (BraidRep.tensorPow g n ≅ 𝟙_ C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hs : ∀ n, Simple (BraidRep.tensorPow g n) := fun n => (hg.tensorPow k n).simple k
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => @SimpleClass.mk C _ _ (BraidRep.tensorPow g n) (hs n))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have := hs i
  have := hs (i + d + 1)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).mp h
  obtain ⟨e'⟩ := nonempty_tensorPow_add_iso g (d + 1) i
  refine ⟨d + 1, Nat.succ_pos d, ?_⟩
  have e'' : BraidRep.tensorPow g (d + 1) ⊗ BraidRep.tensorPow g i ≅ BraidRep.tensorPow g i :=
    e'.symm ≪≫ e.symm
  exact nonempty_iso_unit_of_tensor_iso (hg.tensorPow k i) e''

end Fusion

end TensorCat
