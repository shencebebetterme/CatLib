/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TensorPower
/-
Invertible objects of the Drinfeld centre that lie over the unit object.
-/
public import CatLib.TensorCategory.Center.Averaging.InductionCount
public import CatLib.TensorCategory.InvertibleSimple
public import CatLib.TensorCategory.RankBound

@[expose] public section
open CatLib
/-! # Invertible objects of the Drinfeld centre over the unit object -/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor power `g^{⊗(b + a)}` is the product of the powers `g^{⊗a}` and `g^{⊗b}`. -/
theorem nonempty_tensorPow_add_iso (g : C) (a b : ℕ) :
    Nonempty (tensorPowerObject g (b + a) ≅
      tensorPowerObject g a ⊗ tensorPowerObject g b) := by
  induction a with
  | zero => exact ⟨(λ_ _).symm⟩
  | succ a ih =>
    obtain ⟨e⟩ := ih
    exact ⟨whiskerLeftIso g e ≪≫ (α_ _ _ _).symm⟩

/-- An object with an invertible right factor cancelled: if `X ⊗ Z ≅ Z` for an invertible
object `Z`, then `X` is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_tensor_iso {X Z : C} (hZ : CatLib.IsTensorInvertible Z) (e : X ⊗ Z ≅ Z) :
    Nonempty (X ≅ 𝟙_ C) := by
  have := hZ.isEquivalence_tensorRight
  exact ⟨(tensorRight Z).preimageIso (e ≪≫ (λ_ Z).symm)⟩

/-- Tensor powers of an invertible object are invertible in any monoidal category. -/
theorem _root_.CatLib.IsTensorInvertible.tensorPowerObject {g : C} (hg : IsTensorInvertible g) (n : ℕ) :
    IsTensorInvertible (tensorPowerObject g n) := by
  induction n with
  | zero => exact isTensorInvertible_unit
  | succ n ih => exact hg.tensor ih

end Monoidal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]

include k in
/-- An invertible object of a fusion category has finite order: some positive tensor power of
it is isomorphic to the unit object. -/
theorem _root_.CatLib.IsTensorInvertible.exists_tensorPow_iso_unit {g : C} (hg : CatLib.IsTensorInvertible g) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (tensorPowerObject g n ≅ 𝟙_ C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have := AdmitsTensor.simple_unit k C
  have hs : ∀ n, Simple (tensorPowerObject g n) := fun n => (hg.tensorPowerObject n).simple
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => @SimpleClass.of C _ _ (tensorPowerObject g n) (hs n))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have := hs i
  have := hs (i + d + 1)
  obtain ⟨e⟩ := (SimpleClass.of_eq_iff).mp h
  obtain ⟨e'⟩ := nonempty_tensorPow_add_iso g (d + 1) i
  refine ⟨d + 1, Nat.succ_pos d, ?_⟩
  have e'' : tensorPowerObject g (d + 1) ⊗ tensorPowerObject g i ≅ tensorPowerObject g i :=
    e'.symm ≪≫ e.symm
  exact nonempty_iso_unit_of_tensor_iso (hg.tensorPowerObject i) e''

end Fusion

end CatLib.TensorCategory
