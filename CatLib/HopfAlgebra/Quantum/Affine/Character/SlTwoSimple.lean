/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.TypeA
public import CatLib.HopfAlgebra.Quantum.Affine.Lowering.LoweringSimple
public import CatLib.HopfAlgebra.Quantum.Affine.GrothendieckGroup

@[expose] public section
namespace CatLib.QuantumGroup

theorem CartanDatum.slTwo_isFiniteType : CartanDatum.slTwo.IsFiniteType := by
  intro β hβ
  have h : β 0 ≠ 0 := fun e => hβ (funext fun i => by rw [Subsingleton.elim i 0]; exact e)
  simp [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
    CartanDatum.slTwo, CartanDatum.typeA, CartanMatrix.A]
  nlinarith [sq_pos_of_ne_zero h]

namespace QuantumAffine

theorem qPow_slTwo (r : ℂˣ) (i : Fin 1) : qPow CartanDatum.slTwo r i = r := pow_one r

/-- The rank-one specialization of Drinfeld classification, with a multiset of parameters. -/
theorem exists_slTwo_simple_highest {r : ℂˣ} (hr : ¬ IsOfFinOrder r) (μ : Multiset ℂˣ) :
    ∃ W : TypeOneModule CartanDatum.slTwo r,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo r) W ∧
      ∃ v : W, IsHighestLWeightVector CartanDatum.slTwo r W
        (fun _ => (μ.map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod) v := by
  let f := (μ.map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod
  let P := f.comp (Polynomial.C (r : ℂ) * Polynomial.X)
  have hf : f.eval 0 = 1 := by
    unfold f
    induction μ using Multiset.induction with
    | empty => simp
    | cons b s ih => simp [ih]
  have hp : P.coeff 0 = 1 := by simp [P, Polynomial.coeff_zero_eq_eval_zero, hf]
  have he : (fun i => frPolynomial CartanDatum.slTwo r i P) = fun _ => f := by
    funext i
    unfold P frPolynomial
    rw [qPow_slTwo, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one, one_mul, Polynomial.comp_X]
  have hq : ∀ n : ℕ, n ≠ 0 → r ^ n ≠ 1 := fun n hn e =>
    hr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, e⟩)
  obtain ⟨W, _, _, _, _, _, hs, h1, -, -, v, hv, _⟩ :=
    exists_simple_typeOne_of_isDrinfeldTuple.{0} CartanDatum.slTwo_isFiniteType hq
      (P := fun _ => P) (fun _ => hp)
  rw [he] at hv
  exact ⟨{carrier := W, typeOne := h1}, hs, v, hv⟩

end QuantumAffine

end CatLib.QuantumGroup
