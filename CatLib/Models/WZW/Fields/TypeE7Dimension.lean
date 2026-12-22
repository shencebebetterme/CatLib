/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:17:33 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Exceptions
public import CatLib.Models.WZW.Fields.QuantumSum
public import CatLib.Modular.WZW.TypeE7Fusion
public import CatLib.Modular.WZW.TypeE7Induction
public import CatLib.Modular.WZW.TypeE7Phase

/-! # Simple and global generators from the 56-dimensional representation of E₇ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₇.shiftedLevel k
local notation "N" => 2*E₇.shiftedLevel k
local notation "X" => vector hk
open SlTwo (realField)

def form : ScaledForm E₇ 2 where
  pos := by decide
  entry := ![![4,4,6,8,6,4,2], ![4,7,8,12,9,6,3], ![6,8,12,16,12,8,4],
    ![8,12,16,24,18,12,6], ![6,9,12,18,15,10,5], ![4,6,8,12,10,8,4], ![2,3,4,6,5,4,3]]
  check := by decide +kernel

theorem real_upper : eigenvalueField E₇ k ≤ realField (N) :=
  form.real (List.flatten (List.replicate 9 [0,1,2,3,4,5,6])) (by decide +kernel)

def heights : Fin 28 → ℕ := ![27,25,23,21,19,17,17,15,13,11,9,7,15,13,11,9,9,7,7,5,5,5,3,3,3,1,1,1]

theorem heights_eq : ∀ i : Fin 28, position 0 i = heights i := by decide +kernel

theorem vector_dimension : ((X).qdim : ℂ) =
    ∑ j, (v k ^ heights j + (v k ^ heights j)⁻¹) := by
  have p : E₇.probeValue k (X).integrableModule 0 = ((X).qdim : ℂ) :=
    (E₇.probeValue_integrable k (X) (Weight.vacuum E₇ k)).trans
      (((X).actualCharacter_eq _ (E₇.characters (X))).trans (E₇.character_qdim k (X)))
  rw [← p,vector_probe]
  simp only [y,letter_eq,heights_eq,zpow_natCast]

theorem vector_qdim : (X).qdim = qint κ 10 + (qint κ 18 + qint κ 28) := by
  have p : 1 < κ := by change 1 < k+18; omega
  have nz : v k ≠ 0 := v_ne_zero k
  have eq : v k ^ 2 = zeta κ := zeta_multiple 2 _ (by decide)
  have n : v k ^ 2 - 1 ≠ 0 := by
    rw [eq]
    exact sub_ne_zero.mpr ((Complex.isPrimitiveRoot_exp _ (by omega : κ ≠ 0)).ne_one p)
  have a := qint_eq p 10
  have b := qint_eq p 18
  have c := qint_eq p 28
  rw [← eq] at a b c
  change (qint κ 10 : ℂ) * v k ^ 10 * _ = v k * _ at a
  change (qint κ 18 : ℂ) * v k ^ 18 * _ = v k * _ at b
  change (qint κ 28 : ℂ) * v k ^ 28 * _ = v k * _ at c
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 28 nz) n)
  rw [vector_dimension,Complex.ofReal_add,Complex.ofReal_add]
  generalize v k = q at *
  have t : (∑ j : Fin 28, (q ^ heights j + (q ^ heights j)⁻¹)) * (q^28 * (q^2-1)) =
      q * ((q^2)^10-1)*q^18 + q * ((q^2)^18-1)*q^10 + q * ((q^2)^28-1) := by
    simp only [Fin.sum_univ_succ,heights,Matrix.cons_val_zero,Matrix.cons_val_succ]
    field_simp
    ring
  rw [t]
  linear_combination -q^18*a - q^10*b - c

variable [Fintype (SimpleClass (W .E₇ k))]
local notation "F" => fusionBasedRingData (C := W E₇ k) ℂ

theorem generates :
    (F).globalFPField = ℚ⟮((X).qdim : ℂ)^2⟯ ∧ (F).simpleFPField = ℚ⟮((X).qdim : ℂ)⟯ := by
  let K := ℚ⟮((X).qdim : ℂ)^2⟯
  let L := ℚ⟮((X).qdim : ℂ)⟯
  have p : ∀ a : Weight E₇ k, Bounds K L a := by
    refine vector_induction ?_ (by simp [Bounds])
    intro a b j e ha
    apply Bounds.summand K L _ (x := X)
      ⟨mem_adjoin_simple_self ℚ _,mem_adjoin_simple_self ℚ _⟩ ha
    rw [vector_verlinde hk,ite_eq_left ⟨j,e⟩]
  obtain ⟨g,s⟩ := Bounds.fields K L p
  exact ⟨le_antisymm g (adjoin_simple_le_iff.mpr ((global_le_iff _).mp le_rfl _)),
    le_antisymm s (adjoin_simple_le_iff.mpr ((simple_le_iff _).mp le_rfl _))⟩

theorem global_large (h : 10 ≤ k) : (F).globalFPField = realField κ := by
  have u := (field_bounds (t := E₇) (k := k)).1
  rw [show E₇.lacing = 1 from rfl,one_mul] at u
  apply le_antisymm u
  have m := (global_le_iff _).mp (le_refl (F).globalFPField) (vector (k := k) (by omega))
  rw [vector_qdim] at m
  have p : 28 ≤ κ := by change 28 ≤ k+18; omega
  exact Realized.lower (by decide) (by omega)
    ((Realized.integer (by decide) (by omega)).add (Realized.integer (by decide) p)) _ m

end CatLib.WZW.TypeE7
