/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:30:56 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Input
public import CatLib.NumberTheory.QuarticFourier
public import Mathlib.GroupTheory.Index

/-! # The real coefficients of a labelled quartic Fourier transform

Each involution specifies the kernel of an order-two character. In the
cyclic case the faithful character also bounds the deviation on adjacent
pairs, by the sum of its two real coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.QuarticTrace
open scoped Classical ComplexConjugate
variable {G : Type*} [Group G]

/-- Character with specified two-element kernel, in a fixed labelling. -/
def PairMode (w : Fin 4 ≃ G) (i : Fin 4) (η : G →* ℂˣ) : Prop :=
  ∀ j : Fin 4, (η (w j) : ℂ) = if j = 0 ∨ j = i then 1 else -1

theorem pair_mode (w : Fin 4 ≃ G) (base : w 0 = 1) {i : Fin 4} (ne : i ≠ 0)
    (two : w i ^ 2 = 1) : ∃ η, PairMode w i η := by
  have nz : (1:G) ≠ w i := by rw [← base]; exact w.injective.ne ne.symm
  let H : Subgroup G := {
    carrier := {1,w i}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro a b (rfl|rfl) (rfl|rfl) <;> simp [← sq,two]
    inv_mem' := by
      rintro a (rfl|rfl)
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right (by rw [← sq,two])) }
  have card : Nat.card H = 2 := Set.ncard_pair nz
  have index : H.index = 2 := by
    have eq := H.index_mul_card
    rw [card,← Nat.card_congr w,Nat.card_fin] at eq
    omega
  let χ : G →* ℂ := {
    toFun g := if g ∈ H then 1 else -1
    map_one' := ite_eq_left H.one_mem
    map_mul' a b := by
      rw [Subgroup.mul_mem_iff_of_index_two index]
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha,hb] }
  refine ⟨χ.toHomUnits,fun j => ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  change (if w j ∈ H then (1:ℂ) else -1) = _
  have mem : w j ∈ H ↔ j = 0 ∨ j = i := by
    change w j = 1 ∨ w j = w i ↔ _
    rw [← base,w.injective.eq_iff,w.injective.eq_iff]
  rw [mem]
  split_ifs <;> rfl

namespace PairMode
variable {w : Fin 4 ≃ G} {i : Fin 4} {η : G →* ℂˣ} (mode : PairMode w i η)
include mode

theorem nontrivial : ∃ x, η x ≠ 1 := by
  obtain ⟨j,ne,ne'⟩ : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ i := by fin_cases i <;> decide
  refine ⟨w j,fun h => ?_⟩
  have v := mode j
  rw [h,Units.val_one] at v
  norm_num [ne,ne'] at v

theorem norm_sq (ne : i ≠ 0) (q : Fin 4 → ℝ) :
    ‖∑ j, (η (w j) : ℂ)*(q j:ℂ)‖^2 = (coeff q i)^2 := by
  have eq : (∑ j, (η (w j) : ℂ)*(q j:ℂ)) = (coeff q i:ℂ) := by
    have mat : ∀ j, (η (w j) : ℂ) = if j = 0 ∨ j = i then 1 else -1 := mode
    simp only [mat,coeff,Fin.sum_univ_four]
    fin_cases i
    · exact (ne rfl).elim
    all_goals norm_num; ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end PairMode


/-- Faithful mode expressed on a cyclic ordering. -/
theorem faithful_mode [Fintype G] (w : Fin 4 ≃ G)
    (cyc : ∀ i, w i = w 1 ^ i.val) :
    ∃ η : G →* ℂˣ, (∃ x, (η x)^2 ≠ 1) ∧
      ∀ q : Fin 4 → ℝ, ‖∑ j, (η (w j):ℂ)*(q j:ℂ)‖^2 =
        (q 2 - q 0)^2 + (q 3 - q 1)^2 := by
  have four : w 1 ^ 4 = 1 := by
    have size : Fintype.card G = 4 := by rw [← Fintype.card_congr w,Fintype.card_fin]
    simpa only [size] using (pow_card_eq_one (x := w 1))
  have law (i j : Fin 4) : w (i+j) = w i * w j := by
    rw [cyc (i+j),cyc i,cyc j,Fin.val_add,← pow_eq_pow_mod _ four,pow_add]
  obtain ⟨η,hη,transform⟩ := QuarticFourier.cyclic_mode w law
  refine ⟨η,⟨w 1,fun eq => ?_⟩,fun q => ?_⟩
  · have p := congrArg (fun z : ℂˣ => (z : ℂ)) eq
    rw [Units.val_pow_eq_pow_val,hη] at p
    norm_num [Complex.I_sq] at p
  · rw [transform (fun i => (q i:ℂ)) (fun i => by simp)]
    simp only [Complex.ofReal_re]
    ring

theorem adjacent_sq (q : Fin 4 → ℝ) :
    (coeff q 1)^2 ≤ 2*((q 2-q 0)^2 + (q 3-q 1)^2) := by
  rw [coeff,Fin.sum_univ_four]
  nlinarith only [sq_nonneg (q 2 - q 0 - (q 3 - q 1))]

end CatLib.RankFive.QuarticTrace
