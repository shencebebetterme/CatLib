/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:38:12 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Basis
public import CatLib.OperatorAlgebra.TracialState
public import CatLib.OperatorAlgebra.VonNeumann.TraceExpectation
public import CatLib.OperatorAlgebra.VonNeumann.IndexBridge
public import CatLib.OperatorAlgebra.VonNeumann.BridgeTransfer

@[expose] public section
/-! # Concrete subfactors and finite tracial inclusions

A trace on a concrete factor restricts to a faithful tracial state. Its
trace-preserving conditional expectation equips a pair of factors with the
algebraic inclusion data used for finite Pimsner–Popa bases. A basis computes
the Jones index of the concrete pair by its algebraic trace sum. -/

noncomputable section
open scoped ComplexOrder ENNReal

namespace VonNeumannAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A vector trace, restricted to the algebra. -/
def IsTrace.toLinearMap (ht : M.IsTrace τ) : M.toStarSubalgebra →ₗ[ℂ] ℂ where
  toFun x := τ x.1
  map_add' x y := ht.map_add x.2 y.2
  map_smul' c x := ht.map_smul c x.2

theorem IsTrace.faithful (ht : M.IsTrace τ) : ht.toLinearMap.IsFaithfulTracialState := by
  refine ⟨ht.map_one, fun x y => ht.mul_comm x.2 y.2, fun x => ht.map_star x.2,
    fun x h => lt_of_le_of_ne (ht.star_mul_self_nonneg x.2) fun e => ?_⟩
  exact h (Subtype.ext (ht.eq_zero_of_star_mul_self x.2 e.symm))

/-- A concrete factor has scalar centre in its carrier algebra. -/
theorem IsFactor.scalar (hM : M.IsFactor) (z : M.toStarSubalgebra)
    (hz : ∀ a, a*z = z*a) : ∃ c : ℂ, z = c • (1 : M.toStarSubalgebra) := by
  obtain ⟨c, hc⟩ := hM z.1 z.2 (mem_commutant_iff.2 fun a ha =>
    congrArg Subtype.val (hz ⟨a, ha⟩))
  exact ⟨c, Subtype.ext hc⟩

/-- A trace-preserving expectation as a map of the carrier spaces. -/
def IsTrace.expectation (ht : M.IsTrace τ) (h : N ≤ M) :
    M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra where
  toFun x := ⟨traceExpectation N τ x.1, ht.traceExpectation_mem h x.2⟩
  map_add' x y := Subtype.ext ((ht.isExpectation_traceExpectation h).map_add x.2 y.2)
  map_smul' c x := Subtype.ext ((ht.isExpectation_traceExpectation h).map_smul c x.2)

end VonNeumannAlgebra

namespace CatLib.Subfactor
open VonNeumannAlgebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
  (h : N ≤ M) (hN : N.IsFactor) (hM : M.IsFactor) (ht : M.IsTrace τ)

/-- Tracial inclusion attached to a pair of concrete factors. -/
def Inclusion.ofFactors : Inclusion N.toStarSubalgebra M.toStarSubalgebra where
  ι := StarSubalgebra.inclusion h
  E := ht.expectation h
  expect_one := Subtype.ext (ht.isExpectation_traceExpectation h).map_one
  left a x := Subtype.ext ((ht.isExpectation_traceExpectation h).map_mul_left a.2 x.2)
  right x a := Subtype.ext ((ht.isExpectation_traceExpectation h).map_mul_right x.2 a.2)
  adjoint x := Subtype.ext ((ht.isExpectation_traceExpectation h).map_star x.2)
  tr := (ht.of_le h).toLinearMap
  tr_adjoint a := (ht.of_le h).map_star a.2
  normalized := ht.map_one
  cyclic x y := (ht.traceExpectation_trace h (mul_mem x.2 y.2)).trans
    ((ht.mul_comm x.2 y.2).trans (ht.traceExpectation_trace h (mul_mem y.2 x.2)).symm)
  positive a := by
    have hx := (ht.of_le h).star_mul_self_nonneg a.2
    rw [(ht.of_le h).mul_comm (star_mem a.2) a.2] at hx
    exact (Complex.nonneg_iff.mp hx).1
  faithful a ha := by
    have hp := (Complex.nonneg_iff.mp ((ht.of_le h).star_mul_self_nonneg a.2)).2
    refine Subtype.ext ((ht.of_le h).eq_zero_of_star_mul_self a.2 (Complex.ext ?_ hp.symm))
    rw [(ht.of_le h).mul_comm (star_mem a.2) a.2]
    exact ha
  factor := hM.scalar
  base_factor := hN.scalar

variable (B : Basis (Inclusion.ofFactors h hN hM ht))

/-- The adjoints of a left basis are a quasi-basis for the trace-preserving
expectation. -/
theorem Basis.isQuasiBasis :
    IsQuasiBasis M (traceExpectation N τ) (fun i => star (B.b i).1) := by
  refine ⟨fun i => star_mem (B.b i).2, fun x hx => ?_⟩
  have heq := congrArg M.toStarSubalgebra.subtype (B.expand_star ⟨x, hx⟩)
  rw [map_sum] at heq
  simp only [star_star]
  exact heq

/-- Restrict a concrete quasi-basis to the carrier of the larger algebra,
taking adjoints to use the left module convention. -/
def Basis.ofQuasiBasis {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsQuasiBasis M (traceExpectation N τ) b) :
    Basis (Inclusion.ofFactors h hN hM ht) where
  size := n
  b i := ⟨star (b i), star_mem (hb.mem i)⟩
  expand x := by
    apply Subtype.ext
    change M.toStarSubalgebra.subtype (∑ i, _) = x.1
    rw [map_sum]
    change ∑ i, traceExpectation N τ (x.1 * star (star (b i))) * star (b i) = x.1
    simp only [star_star]
    exact hb.expansion_right (ht.isExpectation_traceExpectation h) x.2

/-- The coordinate maps supplied by the expectation make any finite
Pimsner–Popa basis a dual basis in the concrete factor. -/
theorem Basis.isDualBasis :
    IsDualBasis N M (fun i => (B.b i).1)
      (fun i x => traceExpectation N τ (x * star (B.b i).1)) := by
  simpa only [star_star] using
    (B.isQuasiBasis h hN hM ht).isDualBasis (ht.isExpectation_traceExpectation h)

/-- The Jones index agrees with the algebraic index computed from a finite basis. -/
theorem Basis.jonesIndex_eq_index :
    jonesIndex N M = ENNReal.ofReal B.index := by
  refine jonesIndex_eq_of_isDualBasis h ⟨τ, ht.of_le h⟩ (B.isDualBasis h hN hM ht) _
    (fun σ hσ => ?_)
  rw [Basis.index, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := (B.b i).1
  have ha : a ∈ M := (B.b i).2
  change σ (traceExpectation N τ (a * star a)) = (τ (traceExpectation N τ (a * star a))).re
  have hx := mul_mem ha (star_mem ha)
  rw [IsTrace.eq_of_isFactor hN (ht.of_le h) hσ (ht.traceExpectation_mem h hx),
    ht.traceExpectation_trace h hx, ht.mul_comm ha (star_mem ha)]
  obtain ⟨_, him⟩ := Complex.nonneg_iff.mp (ht.star_mul_self_nonneg ha)
  exact Complex.ext rfl him.symm

/-- A tracial inclusion of concrete factors has finite Jones index precisely
when its algebraic inclusion admits a finite Pimsner–Popa basis. -/
theorem finiteIndex_iff_nonempty_basis :
    jonesIndex N M ≠ ⊤ ↔ Nonempty (Basis (Inclusion.ofFactors h hN hM ht)) := by
  constructor
  · intro hfin
    obtain ⟨_, _, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM h ht hfin
    exact ⟨Basis.ofQuasiBasis h hN hM ht hb⟩
  · rintro ⟨B⟩
    rw [B.jonesIndex_eq_index h hN hM ht]
    exact ENNReal.ofReal_ne_top

end CatLib.Subfactor
