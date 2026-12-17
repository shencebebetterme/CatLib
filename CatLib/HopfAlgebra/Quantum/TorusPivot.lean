/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:39:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo

/-! # The square of the antipode on torus words -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open HopfAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "S" => antipode k (A := U D)
def torusUnit (i : ι) : (U D)ˣ := ⟨K D i, Kinv D i, K_mul_Kinv D i, Kinv_mul_K D i⟩
def torusWord (w : List ι) : (U D)ˣ := (w.map (torusUnit D)).prod
def wordPairing (w : List ι) (j : ι) : ℤ := (w.map fun i ↦ (D.d i : ℤ) * D.A i j).sum
private theorem generatorWeight (i j : ι) : D.w i j = weight D.q ((D.d i : ℤ) * D.A i j) := by
  unfold Datum.w Datum.param weight
  rw [← zpow_natCast, zpow_mul]
private theorem torusWord_conjugate (w : List ι) (x : U D) (c : ι → ℤ)
    (hx : ∀ i, K D i * x * Kinv D i = weight D.q (c i) • x) :
    (torusWord D w).val * x * (torusWord D w).inv = weight D.q ((w.map c).sum) • x := by
  induction w with
  | nil => simp [torusWord,weight]
  | cons i w ih =>
    change (K D i * (torusWord D w).val) * x * ((torusWord D w).inv * Kinv D i) =
      weight D.q (c i + (w.map c).sum) • x
    have a := congrArg (fun u : U D ↦ K D i * u * Kinv D i) ih
    simpa only [mul_assoc, mul_smul_comm, smul_mul_assoc, ← mul_assoc (K D i) x, hx,
      smul_smul, weight, zpow_add, Units.val_mul, mul_comm] using a
theorem conjugate_torusWord_E (w : List ι) (j : ι) :
    (torusWord D w).val * E D j * (torusWord D w).inv = weight D.q (wordPairing D w j) • E D j :=
  torusWord_conjugate D w _ _ (fun i ↦ (conjugate_E D i j).trans (by rw [generatorWeight]))
theorem conjugate_torusWord_F (w : List ι) (j : ι) :
    (torusWord D w).val * F D j * (torusWord D w).inv = weight D.q (-(wordPairing D w j)) • F D j := by
  have hh := torusWord_conjugate D w (F D j) (fun i ↦ -((D.d i : ℤ)*D.A i j)) (fun i ↦
    (conjugate_F D i j).trans (by simp [generatorWeight, weight]))
  have neg (l : List ι) : (l.map fun i ↦ -((D.d i : ℤ)*D.A i j)).sum = -wordPairing D l j := by
    induction l with
    | nil => simp [wordPairing]
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold wordPairing
      simp [add_comm]
  exact hh.trans (by rw [neg])
theorem antipode_sq_of_wordPairing (w : List ι) (hw : ∀ j, wordPairing D w j = (D.d j : ℤ) * 2)
    (x : U D) : S (S x) = (torusWord D w).val * x * (torusWord D w).inv := by
  have commute (j : ι) : Commute (torusWord D w).val (K D j) := by
    clear hw
    induction w with
    | nil => exact Commute.one_left _
    | cons i w ih => exact (show Commute (K D i) (K D j) from torus D i j).mul_left ih
  have gen_eq (a : Generator ι) : S (S (gen D a)) = (torusWord D w).val * gen D a * (torusWord D w).inv := by
    cases a with
    | E i =>
      rw [show gen D (.E i) = E D i from rfl, conjugate_torusWord_E, hw]
      rw [show S (E D i) = -(E D i * Kinv D i) from antipode_gen D (.E i)]
      simp only [map_neg,antipode_mul_antidistrib, E, Kinv, antipode_gen, antipodeValue]
      rw [mul_neg (K D i) (E D i * Kinv D i), neg_neg]
      rw [← mul_assoc, conjugate_E, generatorWeight, D.diag]
    | F i =>
      rw [show gen D (.F i) = F D i from rfl, conjugate_torusWord_F, hw]
      rw [show S (F D i) = -(K D i * F D i) from antipode_gen D (.F i)]
      simp only [map_neg,antipode_mul_antidistrib, K, F, antipode_gen, antipodeValue]
      rw [neg_mul (K D i * F D i) (Kinv D i), neg_neg]
      rw [conjugate_F,generatorWeight,D.diag]
      simp [weight]
    | K i =>
      rw [antipode_gen]
      change S (gen D (.Kinv i)) = _
      rw [antipode_gen]
      change K D i = (torusWord D w).val * K D i * (torusWord D w).inv
      rw [(commute i).eq, mul_assoc, (torusWord D w).val_inv, mul_one]
    | Kinv i =>
      rw [antipode_gen]
      change S (gen D (.K i)) = _
      rw [antipode_gen]
      change Kinv D i = (torusWord D w).val * Kinv D i * (torusWord D w).inv
      have hi : Commute (torusWord D w).val (Kinv D i) := Commute.units_inv_right (u := torusUnit D i) (commute i)
      rw [hi.eq, mul_assoc, (torusWord D w).val_inv, mul_one]
  induction ((adjoin_range_gen D).ge ⟨⟩ : x ∈ Algebra.adjoin k (Set.range (gen D))) using Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨a,rfl⟩ := hx; exact gen_eq a
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => simp [map_add,mul_add,add_mul,ha,hb]
  | mul a b _ _ ha hb => simp [antipode_mul_antidistrib,ha,hb,mul_assoc]
end CatLib.QuantumGroup
