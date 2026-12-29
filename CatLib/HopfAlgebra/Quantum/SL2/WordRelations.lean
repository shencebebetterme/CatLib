/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:21:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TraceCategory
public import CatLib.HopfAlgebra.Quantum.SL2.TensorRepresentation

/-! # The quantum sl₂ relations on arbitrary summands

The coproduct gives the relations on all tensor words. For a retract of
a direct sum, test the relations on the jointly epimorphic components of
the retraction. In particular every operator system used in the trace
quotient carries a representation of the presented Drinfeld–Jimbo algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open QuantumSL2Generator Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

namespace Generators

variable {G : Generators k} {A : DividedOperators k I}

theorem Envelope.jointly_epi (D : Envelope G A) {x y : Matrix I I k}
    (h : ∀ s, x * D.i s = y * D.i s) : x = y := by
  let := D.finite
  let := D.finiteJ
  calc
    x = x * ∑ s, D.i s * D.p s := by rw [D.total,Matrix.mul_one]
    _ = y * ∑ s, D.i s * D.p s := by
      rw [Matrix.mul_sum,Matrix.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]
    _ = y := by rw [D.total,Matrix.mul_one]

/-- The generators carry representations of the presented quantum group. -/
def IsRepresentation (G : Generators k) : Prop :=
  ∀ a, QuantumSL2.Relations G.u (G.act a).ops

variable (hG : G.IsRepresentation)
include hG

theorem Word.relations (w : Word G A) : QuantumSL2.Relations G.u A.ops := by
  induction w with
  | single a => exact hG a
  | append _ b ih => exact tensor_relations ih (hG b)

theorem Envelope.relations (D : Envelope G A) : QuantumSL2.Relations G.u A.ops := by
  let := D.finiteJ
  let := D.eqJ
  have h (s : D.S) := (D.word s).relations hG
  have e (s : D.S) (g : QuantumSL2Generator) :
      A.ops g * D.i s = D.i s * (D.moduleAt s).ops g := (D.incl s).basic g
  have e₂ (s : D.S) (g l : QuantumSL2Generator) :
      A.ops g * A.ops l * D.i s = D.i s * ((D.moduleAt s).ops g * (D.moduleAt s).ops l) := by
    rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,e,Matrix.mul_assoc]
  have e₃ (s : D.S) (g : QuantumSL2Generator) :
      A.ops K * A.ops g * A.ops Kinv * D.i s =
        D.i s * ((D.moduleAt s).ops K * (D.moduleAt s).ops g * (D.moduleAt s).ops Kinv) := by
    rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,e₂,Matrix.mul_assoc]
  constructor <;> apply D.jointly_epi <;> intro s
  · rw [e₂,(h s).inv_right,Matrix.mul_one,Matrix.one_mul]
  · rw [e₂,(h s).inv_left,Matrix.mul_one,Matrix.one_mul]
  · rw [e₃,(h s).conjugate_E,Matrix.smul_mul,e,Matrix.mul_smul]
  · rw [e₃,(h s).conjugate_F,Matrix.smul_mul,e,Matrix.mul_smul]
  · rw [Matrix.sub_mul,e₂,e₂,← Matrix.mul_sub,(h s).commutator,
      Matrix.mul_smul,Matrix.mul_sub,Matrix.smul_mul,Matrix.sub_mul,e,e]

/-- The ordinary quantum group representation on each tensor-generated summand. -/
def Summand.representation (X : Summand G) (hG : G.IsRepresentation) :
    QuantumSL2 G.u →ₐ[k] Matrix X.I X.I k :=
  QuantumSL2.lift _ _ (X.presentation.relations hG)

@[simp] theorem Summand.representation_gen (X : Summand G) (g : QuantumSL2Generator) :
    X.representation hG (QuantumSL2.gen G.u g) = X.act.ops g :=
  QuantumSL2.lift_gen _ _ _ _

end Generators
end CatLib.QuantumSL2
