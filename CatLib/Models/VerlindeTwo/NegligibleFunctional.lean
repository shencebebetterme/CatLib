/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:23:12 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.WordRelations
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! # Negligible maps and rectangular trace functionals

An E-cyclic form is a linear functional on a rectangular matrix space
which slides E from one side to the other. Resolution on both sides
shows that all such forms kill K times a negligible intertwiner.
The commutator relation lets us replace K by its inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix QuantumSL2Generator CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    {q : k} {hq : IsPrimitiveRoot q 8}

/-- Sliding E through a rectangular trace functional. -/
def ECyclic (A : Operators k I) (B : Operators k J) (φ : Module.Dual k (Matrix J I k)) : Prop :=
  ∀ m, φ (B E * m) = φ (m * A E)

/-- The matrix form of the same trace radical used in the quotient. -/
def Negligible (A : DividedOperators k I) (B : DividedOperators k J) (f : Matrix J I k) : Prop :=
  ∀ g : Matrix I J k, DividedIntertwines A B g → trace (A.ops K * (g * f)) = 0

theorem Summand.radical_iff (X Y : Summand hq) (f : X ⟶ Y) :
    f ∈ (Summand.qtrace hq).radical X Y ↔ Negligible X.act Y.act f.val := by
  constructor
  · intro h g hg
    exact h ⟨g,hg⟩
  · intro h g
    exact h g.val g.property

variable {A : DividedOperators k I} {B : DividedOperators k J}
    {f : Matrix J I k} {φ : Module.Dual k (Matrix J I k)}

theorem ECyclic.discard_right (hφ : ECyclic A.ops B.ops φ) (hf : Intertwines B.ops A.ops f)
    {m : Matrix I I k} (hm : TraceZero A.ops m) :
    φ (B.ops K * f * m) = 0 := by
  rw [hf K,Matrix.mul_assoc]
  apply hm.annihilate (φ ∘ₗ mulLeftLinearMap I k f)
  intro x
  change φ (f * (A.ops E * x)) = φ (f * (x * A.ops E))
  rw [← Matrix.mul_assoc,← hf E,Matrix.mul_assoc,hφ,Matrix.mul_assoc]

theorem ECyclic.discard_left (hφ : ECyclic A.ops B.ops φ) (hf : Intertwines B.ops A.ops f)
    {m : Matrix J J k} (hm : TraceZero B.ops m) :
    φ (B.ops K * m * f) = 0 := by
  apply hm.annihilate (φ ∘ₗ mulRightLinearMap J k f)
  intro x
  change φ (B.ops E * x * f) = φ (x * B.ops E * f)
  rw [Matrix.mul_assoc,hφ,Matrix.mul_assoc,Matrix.mul_assoc,hf E]

private theorem ECyclic.zero_of_blocks (hφ : ECyclic A.ops B.ops φ)
    (hf : DividedIntertwines B A f)
    {m : Matrix I I k} (hm : Resolution hq A m)
    (hz : ∀ (a : Weight) (i : Matrix I (BasisIndex a) k),
      DividedIntertwines A (dividedAction hq a) i → f * i = 0) :
    φ (B.ops K * f * m) = 0 := by
  induction hm with
  | discard h => exact hφ.discard_right hf.basic h
  | @factor a i p hi hp =>
    rw [Matrix.mul_assoc,← Matrix.mul_assoc f,hz a i hi,Matrix.zero_mul,Matrix.mul_zero,map_zero]
  | add _ _ hx hy => rw [Matrix.mul_add,map_add,hx,hy,zero_add]

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
private theorem ECyclic.resolve_left (hφ : ECyclic A.ops B.ops φ)
    (hf : DividedIntertwines B A f) (hA : Resolution hq A 1)
    {m : Matrix J J k} (hm : Resolution hq B m)
    (hz : ∀ (a b : Weight) (i : Matrix I (BasisIndex a) k) (p : Matrix (BasisIndex b) J k),
      DividedIntertwines A (dividedAction hq a) i →
      DividedIntertwines (dividedAction hq b) B p → p * f * i = 0) :
    φ (B.ops K * m * f) = 0 := by
  induction hm with
  | discard h => exact hφ.discard_left hf.basic h
  | @factor b i p hi hp =>
    have h := (hi.comp hp).comp hf
    rw [Matrix.mul_assoc,← Matrix.mul_one (B.ops K * (i * p * f))]
    apply hφ.zero_of_blocks h hA
    intro a j hj
    rw [Matrix.mul_assoc i,Matrix.mul_assoc,hz a b j p hj hp,Matrix.mul_zero]
  | add _ _ hx hy => rw [Matrix.mul_add,Matrix.add_mul,map_add,hx,hy,zero_add]

/-- All E-cyclic forms vanish on K times a negligible matrix. -/
theorem Negligible.annihilate [CharZero k] (h : Negligible A B f)
    (hA : Resolution hq A 1) (hB : Resolution hq B 1)
    (hf : DividedIntertwines B A f) (hφ : ECyclic A.ops B.ops φ) :
    φ (B.ops K * f) = 0 := by
  have hz := (Resolution.radical_iff hq hA hB hf).mp h
  simpa only [Matrix.mul_one] using hφ.resolve_left hf hA hB hz

omit [DecidableEq I] in
/-- The two pivotal weights give the same result on an intertwiner.
Only the commutator relation and sliding E are used. -/
theorem ECyclic.spherical {X : Operators k I} {Y : Operators k J}
    (hφ : ECyclic X Y φ) (hf : Intertwines Y X f)
    (hY : QuantumSL2.Relations (parameter hq) Y) :
    φ (Y K * f) = φ (Y Kinv * f) := by
  have h : φ ((Y E * Y F - Y F * Y E) * f) = 0 := by
    rw [Matrix.sub_mul,map_sub,sub_eq_zero,Matrix.mul_assoc,hφ,Matrix.mul_assoc,
      Matrix.mul_assoc,hf E]
  have ne : ((parameter hq : k) - (parameter hq : k)⁻¹)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply sub_ne_zero.mpr
    change q ≠ q⁻¹
    intro e
    apply hq.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide)
    rw [sq,← mul_inv_cancel₀ (hq.ne_zero (by decide))]
    exact congrArg (q * ·) e
  rw [hY.commutator,Matrix.smul_mul,map_smul,smul_eq_mul,Matrix.sub_mul,map_sub] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ne)

end CatLib.VerlindeTwo
