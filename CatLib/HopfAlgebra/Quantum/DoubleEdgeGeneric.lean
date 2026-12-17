/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:27:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgePowers
public import CatLib.HopfAlgebra.Quantum.WeylBraid

/-! # The generic transfer formula at a double edge

The normalized iterated bracket on the reflected pair agrees with the
reversal of the original bracket. The two transformed Serre relations
extend this first-order computation to all divided powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open MulOpposite Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) {i j : ι}
namespace Edge

theorem op_serre {R : Type} [Ring R] [Algebra k R]
    (q : kˣ) (m : ℕ) (x y : R) (hs : serre q m x y = 0) :
    serre q m (op x) (op y) = 0 := by
  have e (n : ℕ) : ∃ c : k, unop (adString q (-(m : ℤ)) (op x) (op y) n) =
      c • adString q⁻¹ (-(m : ℤ)) x y n := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c * -weight q (-(m : ℤ)+2*n), ?_⟩
      rw [adString_succ, adString_succ, bracket, bracket, unop_sub, unop_smul, unop_mul,
        unop_mul, unop_op, hc, smul_mul_assoc, mul_smul_comm, smul_comm (weight q _),
        ← smul_sub, mul_smul, neg_smul, smul_sub (weight q _), smul_smul (weight q _), weight_inv,
        ← weight_add, add_neg_cancel, weight_zero, one_smul, neg_sub]
  obtain ⟨c,hc⟩ := e (m+1)
  apply unop_injective
  change unop (serre q m (op x) (op y)) = c • serre q⁻¹ m x y at hc
  rw [hc, serre_inv, hs, smul_zero, unop_zero]

local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "p" => (Datum.param (generic D) j)
local notation "x" => root D s i
local notation "y" => root D s j
local notation "a" => D.mult i j
local notation "b" => D.mult j i
local notation "A" => DoubleEdge.root q x y a
local notation "B" => self D s i

theorem parameters (hij : i ≠ j) : weight q a = weight p b := by
  have e := congrArg (fun u : Frac => u⁻¹) ((generic D).w_symm i j)
  rw [Datum.w_inv, Datum.w_inv, weight_inv, weight_inv] at e
  change weight q (-D.A i j) = weight p (-D.A j i) at e
  rw [← D.neg_mult hij, ← D.neg_mult hij.symm, neg_neg, neg_neg] at e
  exact e

theorem mult_product (hij : i ≠ j) {m : ℕ} (hm : D.A i j * D.A j i = m) : a*b = m := by
  rw [← D.neg_mult hij, ← D.neg_mult hij.symm, neg_mul_neg, ← Nat.cast_mul] at hm
  exact_mod_cast hm

private theorem double (hij : i ≠ j) (hm : D.A i j * D.A j i = 2) :
    serre p b A B = 0 ∧ adString p⁻¹ (-(b : ℤ)) A B b =
      weight q 2 • unop (adString p⁻¹ (-(b : ℤ)) (op y) (op x) b) := by
  have h := action D s i j hij
  have h₁ := quantumInteger_one G i
  have hs := relation D s i j hij
  have hs' := relation D s j i hij.symm
  have hp := parameters D hij
  have hm' : a*b = 2 := mult_product D hij hm
  have alt : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 := by
    have ha := Nat.le_of_dvd (by decide : 0 < 2) (show a ∣ 2 from ⟨b, hm'.symm⟩)
    interval_cases a <;> simp_all
  rcases alt with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp only [ha, hb, Nat.cast_one, Nat.cast_ofNat] at h hs hs' hp ⊢
    exact DoubleEdge.long q p x y B _ h hp hs hs' h₁
  · simp only [ha, hb, Nat.cast_one, Nat.cast_ofNat] at h hs hs' hp ⊢
    exact DoubleEdge.short q p x y B _ h hp.symm hs hs' h₁ (factorial_ne_zero (D.pos i) 2)

local notation "P" => offImage D s i j
local notation "Q" => selfImage D s i

private theorem pair (hij : i ≠ j) (hm : D.A i j * D.A j i = 2) :
    serre p b P Q = 0 ∧ adString p⁻¹ (-(b : ℤ)) P Q b =
      unop (adString p⁻¹ (-(b : ℤ)) (op y) (op x) b) := by
  obtain ⟨hs,he⟩ := double D s hij hm
  have hc : (offScale D s i ^ a)^b * selfScale D s i = weight q (-2) := by
    rw [← pow_mul, show a*b = 2 from mult_product D hij hm]
    cases s with
    | pos => rw [offScale, selfScale, mul_one, sq, neg_mul_neg, ← weight_add]; rfl
    | neg => rw [offScale, selfScale, one_pow, one_mul]
  constructor
  · rw [serre, offImage, selfImage, adString_smul, ← serre, hs, smul_zero]
  · rw [offImage, selfImage, adString_smul, hc, he, smul_smul, ← weight_add,
      neg_add_cancel, weight_zero, one_smul]

theorem normalize (hij : i ≠ j) (hm : D.A i j * D.A j i = 2) (n : ℕ) :
    quantumFactorial q n •
      (∑ t ∈ range (n*b+1), (-weight p 1)^t •
      (reflectedOff D i s j (n*b-t) * reflectedSelf D i s n * reflectedOff D i s j t)) =
    (DoubleEdge.root p P Q b)^n := by
  have hn (t : ℕ) : quantumFactorial p t ≠ 0 := factorial_ne_zero (D.pos j) t
  apply Adjoint.divided_power p P q Q _ _ _ (offImage_pow D s i j hij)
    (selfImage_pow D s i) b (pair D s hij hm).1 _ n (hn _)
  rw [DoubleEdge.root, smul_inv_smul₀ (hn b)]

theorem reverse (hij : i ≠ j) (hm : D.A i j * D.A j i = 2) (n : ℕ) :
    quantumFactorial q n •
      (∑ t ∈ range (n*b+1), (-weight p 1)^t •
      (divided D s j t * divided D s i n * divided D s j (n*b-t))) =
    (DoubleEdge.root p P Q b)^n := by
  have hn (t : ℕ) : quantumFactorial p t ≠ 0 := factorial_ne_zero (D.pos j) t
  have e := Adjoint.divided_power p (op y) q (op x) (op (DoubleEdge.root p P Q b))
    (op ∘ divided D s j) (op ∘ divided D s i)
    (fun t => by simp [← op_pow, root_pow]) (fun t => by simp [← op_pow, root_pow])
    b (op_serre p b y x (relation D s j i hij.symm))
    (by
      apply unop_injective
      rw [unop_smul, unop_op, DoubleEdge.root, smul_inv_smul₀ (hn b), (pair D s hij hm).2])
    n (hn _)
  simpa only [unop_smul, Finset.unop_sum, unop_mul, Function.comp_apply, unop_op, unop_pow,
    ← mul_assoc] using congrArg unop e

end Edge

/-- Equality of the two integral expressions over the generic field, in every order. -/
theorem doubleEdgeTransfer (hij : i ≠ j) (hm : D.A i j * D.A j i = 2) (n : ℕ) :
    doubleEdgeIdentity D s i j n :=
  smul_right_injective _ (factorial_ne_zero (D.pos i) n)
    ((Edge.normalize D s hij hm n).trans (Edge.reverse D s hij hm n).symm)

end CatLib.QuantumGroup.Lusztig
