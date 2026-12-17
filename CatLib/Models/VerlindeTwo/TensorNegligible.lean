/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:24:55 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.NegligibleFunctional

/-! # The trace radical is a tensor ideal on both sides

For right tensoring, the partial trace with K is E-cyclic. On the left
one uses the inverse weight instead. The extra term in the coproduct
of E then cancels by sliding K around the trace. The commutator relation
identifies the two pivotal traces, even on the nonsemisimple modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix QuantumSL2Generator
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k I J M : Type} [Field k] [Fintype I] [Fintype J] [Fintype M]
    {q : k} {hq : IsPrimitiveRoot q 8}

namespace Negligible

/-- Close a rectangular matrix against the chosen return map. -/
def close (g : Matrix I J k) : Module.Dual k (Matrix J I k) :=
  (Matrix.traceLinearMap J k k) ∘ₗ mulRightLinearMap J k g

theorem close_apply (g : Matrix I J k) (x : Matrix J I k) : close g x = trace (x * g) := rfl

theorem slide {X : Operators k I} {Y : Operators k J} {g : Matrix I J k}
    (hg : Intertwines X Y g) (l : QuantumSL2Generator) (x : Matrix J I k) :
    close g (Y l * x) = close g (x * X l) := by
  rw [close_apply,close_apply,Matrix.mul_assoc x,hg l,← Matrix.mul_assoc x,
    Matrix.mul_assoc (Y l),trace_mul_comm]

variable [DecidableEq I] [DecidableEq J] [DecidableEq M]
    {X : Operators k I} {Y : Operators k J} {Z : Operators k M}

/-- The weighted partial trace on the right slides E. -/
theorem right_cyclic {g : Matrix (I × M) (J × M) k}
    (hg : Intertwines (tensor X Z) (tensor Y Z) g) :
    ECyclic X Y (close g ∘ₗ Matrix.kroneckerBilinear.flip (Z K)) := by
  intro x
  have e := slide hg E (x ⊗ₖ (1 : Matrix M M k))
  simp only [tensor,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,map_add,add_left_inj] at e
  exact e

/-- On the left the inverse-weighted partial trace slides E.
The intermediate term with K⁻¹ E K⁻¹ is what cancels the other
summand of the E coproduct. -/
theorem left_cyclic {g : Matrix (M × I) (M × J) k}
    (hZ : QuantumSL2.Relations (parameter hq) Z)
    (hg : Intertwines (tensor Z X) (tensor Z Y) g) :
    ECyclic X Y (close g ∘ₗ Matrix.kroneckerBilinear (Z Kinv)) := by
  intro x
  have ek := slide hg K ((Z Kinv * Z E * Z Kinv) ⊗ₖ x)
  have er : Z K * (Z Kinv * Z E * Z Kinv) = Z E * Z Kinv := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hZ.inv_right,Matrix.one_mul]
  have el : Z Kinv * Z E * Z Kinv * Z K = Z Kinv * Z E := by
    rw [Matrix.mul_assoc,hZ.inv_left,Matrix.mul_one]
  simp only [tensor,← mul_kronecker_mul,er,el] at ek
  have e := slide hg E (Z Kinv ⊗ₖ x)
  simp only [tensor,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,map_add,ek,add_right_inj] at e
  exact e

variable [CharZero k] {A : DividedOperators k I} {B : DividedOperators k J}
    {C : DividedOperators k M} {f : Matrix J I k}

local notation "T" => DividedOperators.tensor (parameter hq)

/-- Right tensoring preserves negligible maps between tensor-generated modules. -/
theorem tensorRight (h : Negligible A B f) (hf : DividedIntertwines B A f)
    (hA : Resolution hq A 1) (hB : Resolution hq B 1) (C : DividedOperators k M) :
    Negligible (T A C) (T B C) (f ⊗ₖ (1 : Matrix M M k)) := by
  intro g hg
  rw [Resolution.cycle (hf.product (DividedIntertwines.id C) (parameter hq)),← Matrix.mul_assoc]
  change trace (((B.ops K ⊗ₖ C.ops K) * (f ⊗ₖ (1 : Matrix M M k))) * g) = 0
  rw [← mul_kronecker_mul,Matrix.mul_one]
  exact h.annihilate hA hB hf (right_cyclic hg.basic)

/-- Left tensoring also preserves negligible maps, by the inverse pivotal trace. -/
theorem tensorLeft (h : Negligible A B f) (hf : DividedIntertwines B A f)
    (hA : Resolution hq A 1) (hB : Resolution hq B 1)
    (hb : QuantumSL2.Relations (parameter hq) B.ops)
    (hc : QuantumSL2.Relations (parameter hq) C.ops) :
    Negligible (T C A) (T C B) ((1 : Matrix M M k) ⊗ₖ f) := by
  intro g hg
  have p := (DividedIntertwines.id C).product hf (parameter hq)
  have cyclic : ECyclic (tensor C.ops A.ops) (tensor C.ops B.ops) (close g) :=
    slide hg.basic E
  rw [Resolution.cycle p,← Matrix.mul_assoc]
  change close g (tensor C.ops B.ops K * ((1 : Matrix M M k) ⊗ₖ f)) = 0
  rw [cyclic.spherical p.basic (tensor_relations hc hb),tensor,← mul_kronecker_mul,
    Matrix.mul_one]
  have e := left_cyclic hc hg.basic
  exact (e.spherical hf.basic hb).symm.trans (h.annihilate hA hB hf e)

end Negligible
end CatLib.VerlindeTwo
