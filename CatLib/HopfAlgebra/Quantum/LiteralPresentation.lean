/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:47:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.CompositeRoot
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # A proper Hopf ideal in the simple-power presentation of type A₂ -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra Bialgebra HopfAlgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Oscillator

variable {k : Type*} [Field k] (q : kˣ) (ok : (q:k) ≠ (q:k)⁻¹)
    {l : ℕ} (hl : 2 < l) (hq : IsPrimitiveRoot q l)
local notation "A" => datum q ok

variable (odd : Odd l)
include hq odd

theorem diagonal (i : Fin 2) : IsPrimitiveRoot ((A).w i i) l := by
  rw [Datum.w,(A).diag,weight_eq,show (2:ℤ) = (↑(2:ℕ) : ℤ) by rfl,zpow_natCast]
  have a : IsPrimitiveRoot ((A).param i) l := by simpa [Datum.param, datum, Datum.typeA, CartanDatum.typeA] using hq
  exact (IsPrimitiveRoot.coe_units_iff.mpr a).pow_of_coprime _ (Nat.coprime_two_left.mpr odd)

theorem powerHopf [NeZero l] : Ideal.IsHopfIdeal k (simpleIdeal A l).asIdeal :=
  simpleIdeal_hopf A (diagonal q ok hq odd)

include hl

/-- The nonsimple root power is primitive and nonzero. Its Hopf ideal
omits a simple root generator, so it is strictly below the augmentation
ideal. This concerns the literal presentation only. -/
theorem proper_hopf_ideal :
    letI : NeZero l := ⟨by omega⟩
    letI := powerHopf q ok hq odd
    let x := project A l (composite q ok)^l
    let y := project A l (E A 0)
    let I := TwoSidedIdeal.span ({x} : Set (SimpleQuotient A l))
    IsPrimitiveElem k x ∧ x ≠ 0 ∧ Ideal.IsHopfIdeal k I.asIdeal ∧
      x ∈ I ∧ counit (R := k) y = 0 ∧ y ∉ I := by
  let : NeZero l := ⟨by omega⟩
  let := powerHopf q ok hq odd
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (simpleIdeal A l).asIdeal
  let x := project A l (composite q ok)^l
  let y := project A l (E A 0)
  have p := simple_powers A l
  have prim : IsPrimitiveElem k x :=
    SingleEdge.primitive_power A 0 1 (by rfl) (by rfl) (diagonal q ok hq odd 0) π
      (p 0).1 (p 0).2.2 (p 1).2.2
  refine ⟨prim,(unbounded q ok hl hq).ne_zero l,?_,TwoSidedIdeal.subset_span rfl,?_,?_⟩
  · apply skew_span_hopf
    rintro _ (rfl : _ = x)
    exact ⟨1,1,(1 : GroupLike k (SimpleQuotient A l)).isGroupLikeElem_val,prim⟩
  · change counit (R := k) (π (E A 0)) = 0
    rw [CoalgHomClass.counit_comp_apply]
    exact (isSkewPrimitive_E A 0).counit_eq_zero
  obtain ⟨f,fx,fy⟩ := detects q ok hl hq
  have le : TwoSidedIdeal.span ({x} : Set (SimpleQuotient A l)) ≤ TwoSidedIdeal.ker f := by
    apply TwoSidedIdeal.span_le.mpr
    rintro z (rfl : z = x)
    exact (TwoSidedIdeal.mem_ker _).mpr fx
  exact fun h => fy ((TwoSidedIdeal.mem_ker f).mp (le h))

omit hq hl odd in
/-- The order-five example over the ground field of §5 also passes
the coprimality test in Theorem 5.1. -/
theorem order_five :
    ∃ D : Datum ℂ (Fin 2), D.A = CartanMatrix.A 2 ∧ D.d = (fun _ => 1) ∧
      IsPrimitiveRoot D.q 5 ∧ Nat.Coprime 5 D.A.det.natAbs ∧
      ¬ FiniteDimensional ℂ (SimpleQuotient D 5) ∧
      ∃ h : Ideal.IsHopfIdeal ℂ (simpleIdeal D 5).asIdeal, letI := h
        ∃ I : TwoSidedIdeal (SimpleQuotient D 5), Ideal.IsHopfIdeal ℂ I.asIdeal ∧
          I ≠ ⊥ ∧ ∃ y, counit (R := ℂ) y = 0 ∧ y ∉ I := by
  let z := Complex.exp (2 * Real.pi * Complex.I / 5)
  let u : ℂˣ := Units.mk0 z (Complex.exp_ne_zero _)
  have pr : IsPrimitiveRoot u 5 := by
    apply IsPrimitiveRoot.coe_units_iff.mp
    change IsPrimitiveRoot z 5
    simpa [z] using Complex.isPrimitiveRoot_exp 5 (by decide)
  let t := admissible u (by decide : 2 < 5) pr
  let D := datum u t
  refine ⟨D,rfl,rfl,pr,?_,infinite u (by decide) pr,powerHopf u t pr (by decide),?_⟩
  · have det : D.A.det = 3 := by
      change (CartanMatrix.A 2).det = 3
      rw [Matrix.det_fin_two]
      decide
    rw [det]; decide
  obtain ⟨_,nz,hopf,hx,cy,hy⟩ := proper_hopf_ideal u t (by decide) pr (by decide)
  refine ⟨_,hopf,?_,_,cy,hy⟩
  intro e
  rw [e,TwoSidedIdeal.mem_bot] at hx
  exact nz hx

end Oscillator
end CatLib.QuantumGroup
