/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:36:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleEdgePair

/-! # Reduction of the divided triple-edge identity to the reflected commutator -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
open MulOpposite Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) {i j : ι}
local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "p" => (Datum.param (generic D) j)
local notation "a" => D.mult i j
local notation "b" => D.mult j i
local notation "x" => root D s i
local notation "y" => root D s j
local notation "X" => offImage D s j i
local notation "Y" => selfImage D s j
local notation "Z" => offImage D (opposite s) j i
local notation "h" => offToral D s j i
local notation "u" => offToral D (opposite s) j i
local notation "H" => toral D s j
local notation "A" => DoubleEdge.root q X Y a
local notation "B" => -(h*Z)

private theorem twice_self_pow (hij : i ≠ j) (n : ℕ) :
    (selfScale D s i • B)^n = quantumFactorial q n • twiceSelf D i s j n := by
  have ht : u*h = 1 := by
    have e := offToral_inv D (opposite s) j i
    rwa [show opposite (opposite s) = s by cases s <;> rfl] at e
  have he := torus_reverse (offToral_root D (opposite s) hij.symm)
    (offToral_inv D s j i) ht
  have hz : h*Z = weight q 2 • (Z*h) := by
    rw [he, smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul]
  rw [self_pow D s i Z h _ hz (offImage_pow D (opposite s) j i hij.symm)]
  cases s <;> rfl

private theorem reflected_relations (hij : i ≠ j) (hm : D.A i j * D.A j i = 3) :
    serre q a X Y = 0 ∧ serre p b Y X = 0 := by
  have hp := parameters D hij.symm
  have hm' : b*a = 3 := (Nat.mul_comm _ _).trans (mult_product D hij hm)
  obtain ⟨e,f,_⟩ := Middle.pair p q y x (self D s j) (H*H)
    (action D s j i hij.symm) hp hm' (relation D s j i hij.symm)
    (relation D s i j hij) (quantumInteger_one G j) (fun n => factorial_ne_zero (D.pos j) n)
  exact ⟨scale_serre q _ _ a _ _ e, scale_serre p _ _ b _ _ f⟩

private theorem twice_off_pow (hij : i ≠ j) (hm : D.A i j * D.A j i = 3) (n : ℕ) :
    (offScale D s i ^ a • A)^n = quantumFactorial p n • twiceOff D i s j n :=
  off_pow D s i j X Y _ _ (offImage_pow D s j i hij.symm) (selfImage_pow D s j)
    (reflected_relations D s hij hm).1 n

private theorem middle_eq (hij : i ≠ j) (hm : D.A i j * D.A j i = 3) :
    Middle.value q p X Y a = unop (Middle.value q p (op x) (op y) a) := by
  have hc : offScale D s j ^ 2 * selfScale D s j = weight p (-2) := by
    cases s with
    | pos => rw [offScale, selfScale, mul_one, sq, neg_mul_neg, ← weight_add]; rfl
    | neg => rw [offScale, selfScale, one_pow, one_mul]
  exact Middle.reflection q p x y (self D s j) (H*H) (action D s j i hij.symm)
    (parameters D hij) (mult_product D hij hm) (relation D s i j hij)
    (relation D s j i hij.symm) (quantumInteger_one G j) (fun n => factorial_ne_zero (D.pos j) n)
    _ _ hc

local notation "C" => ((quantumFactorial p b)⁻¹ * ((offScale D s i ^ a)^b * selfScale D s i))

private theorem forward (hij : i ≠ j) (hm : D.A i j * D.A j i = 3)
    (hc : X*Z-Z*X = (generic D).coeff i • (u-h)) (n : ℕ) :
    quantumFactorial q n •
      (∑ t ∈ range (n*b+1), (-weight p 1)^t •
        (twiceOff D i s j (n*b-t) * twiceSelf D i s j n * twiceOff D i s j t)) =
    (C • weight q 2 • Middle.value q p X Y a)^n := by
  have hr := reflected_relations D s hij hm
  have ha := action_of_torus q a X Y Z h u (offToral_inv D s j i)
    (offToral_root D s hij.symm) (offToral_self D s hij.symm) hc (self_off_comm D s hij.symm)
  obtain ⟨hs,_,he⟩ := Middle.pair q p X Y B (h*h) ha (parameters D hij)
    (mult_product D hij hm) hr.1 hr.2 (quantumInteger_one G i)
    (fun t => factorial_ne_zero (D.pos i) t)
  rw [pair_pow D s i j A B _ _ (twice_off_pow D s hij hm) (twice_self_pow D s hij) hs, he]

local notation "U₀" => op (toral D (opposite s) i)
local notation "Z₀" => op (root D (opposite s) i)
local notation "A₀" => DoubleEdge.root q (op x) (op y) a
local notation "B₀" => -(U₀ * Z₀)

private theorem backward (hij : i ≠ j) (hm : D.A i j * D.A j i = 3) (n : ℕ) :
    quantumFactorial q n •
      (∑ t ∈ range (n*b+1), (-weight p 1)^t •
        (reverseOff D i s j t * reverseSelf D i s n * reverseOff D i s j (n*b-t))) =
    (C • weight q 2 • unop (Middle.value q p (op x) (op y) a))^n := by
  obtain ⟨hs,_,he⟩ := Middle.pair q p (op x) (op y) B₀ (U₀*U₀) (op_action D s hij)
    (parameters D hij) (mult_product D hij hm)
    (op_serre q a x y (relation D s i j hij)) (op_serre p b y x (relation D s j i hij.symm))
    (quantumInteger_one G i) (fun t => factorial_ne_zero (D.pos i) t)
  have e := pair_pow D s i j A₀ B₀ (op ∘ reverseOff D i s j) (op ∘ reverseSelf D i s)
    (reverse_off_pow D s i j hij) (reverse_self_pow D s i) hs n
  rw [he] at e
  simpa only [unop_smul, Finset.unop_sum, unop_mul, Function.comp_apply, unop_op, unop_pow,
    ← mul_assoc] using congrArg unop e

theorem triple_of_comm (hij : i ≠ j) (hm : D.A i j * D.A j i = 3)
    (hc : X*Z-Z*X = (generic D).coeff i • (u-h)) (n : ℕ) :
    tripleEdgeIdentity D s i j n := by
  have e := forward D s hij hm hc n
  rw [middle_eq D s hij hm] at e
  exact smul_right_injective _ (factorial_ne_zero (D.pos i) n)
    (e.trans (backward D s hij hm n).symm)

end CatLib.QuantumGroup.Lusztig.Edge
