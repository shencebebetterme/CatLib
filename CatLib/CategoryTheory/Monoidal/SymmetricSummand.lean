/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.AlternatingPower
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-! # An obstruction to splitting off a unit after scalar extension -/

@[expose] public section
noncomputable section
namespace CatLib.AlternatingPower
open CategoryTheory MonoidalCategory Limits BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k]
  {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C] [SymmetricCategory D] [Preadditive C] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D] [Linear k C] [Linear k D]

local notation "U" => 𝟙_ C

theorem symmetrizer_unit (n : ℕ) : symmetrizer k (U) n = 𝟙 _ := by
  have cross : (β_ (U) (U)).hom = 𝟙 _ := by
    apply (cancel_mono (λ_ (U)).hom).mp
    rw [braiding_leftUnitor, Category.id_comp, unitors_equal]
  have fixed {m : ℕ} (g) (adj : (tensorCrossing (U)).Adjacent (U) m g) : g = 𝟙 _ := by
    induction adj with
    | head m => simp [tensorCrossing, rightSwap, cross]
    | next _ ih => rw [ih, CategoryTheory.Functor.map_id]
  have eq := (tensorCrossing (U)).comp_projector (U) k n
    (by exact_mod_cast n.factorial_ne_zero) (𝟙 _)
    (fun g hg => by rw [fixed _ hg, Category.id_comp])
  rwa [Category.id_comp] at eq

include k in
theorem sum_ne_zero_of_unit_retract (X : C) (nz : ¬ IsZero (U)) (r : Retract (U) X) (n : ℕ) :
    total false X n ≠ 0 := by
  intro e
  have t := natural_sum false r.i n
  rw [e, comp_zero] at t
  have zero : total false (U) n = 0 := by
    simpa only [Category.assoc, map_retract r.i r.r r.retract, Category.comp_id, zero_comp]
      using congrArg (· ≫ map r.r n) t
  have h := symmetrizer_unit k (C := C) n
  change ((n.factorial : k)⁻¹) • total false (U) n = 𝟙 _ at h
  rw [zero, smul_zero] at h
  have z : IsZero (obj (U) n) := (IsZero.iff_id_eq_zero _).mpr h.symm
  clear h zero t e
  induction n with
  | zero => exact nz z
  | succ n ih => exact ih (z.of_iso (ρ_ _).symm)

/-- EGNO 9.10.8, necessity. The target may be the category of modules
over any nonzero commutative extension algebra. -/
theorem symmetrizer_ne_zero_after_split (F : C ⥤ D) [F.Braided] [F.Additive] (X : C)
    (nz : ¬ IsZero (𝟙_ D)) (r : Retract (𝟙_ D) (F.obj X)) (n : ℕ) :
    symmetrizer k X n ≠ 0 := by
  intro e
  have h : ((n.factorial : k)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast n.factorial_ne_zero)
  have zero : total false X n = 0 := by
    simpa only [symmetrizer, InvolutiveCrossing.projector, inv_smul_smul₀ h, smul_zero]
      using! congrArg (fun t => ((n.factorial : k)⁻¹)⁻¹ • t) e
  apply sum_ne_zero_of_unit_retract k (F.obj X) nz r n
  apply (cancel_mono (comparison F X n).hom).mp
  rw [functor_natural_sum, zero, F.map_zero, comp_zero, zero_comp]

end CatLib.AlternatingPower
