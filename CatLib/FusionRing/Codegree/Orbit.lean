/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:56:35 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Extension
public import CatLib.NumberTheory.ReciprocalTrace

/-! # Trace weights of a Galois orbit of fusion-ring blocks -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module TensorProduct BasedRingData IntermediateField
open scoped TensorProduct Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Fintype I] [Ring A] {B : BasedRingData I A}
local notation "R" => ℂ ⊗[ℤ] A
variable {f : ℂ} [FiniteDimensional ℚ ℚ⟮f⟯] {d : ℕ}
local notation "J" => ℚ⟮f⟯ →ₐ[ℚ] ℂ
local notation "g" => AdjoinSimple.gen ℚ f

/-- A block for each conjugate of a formal codegree. -/
structure Orbit (B : BasedRingData I A) (f : ℂ) (d : ℕ) where
  point : (ℚ⟮f⟯ →ₐ[ℚ] ℂ) → ℂ ⊗[ℤ] A
  block : ∀ i, Block (point i)
  trace : ∀ i, B.complexTrace (point i) = d / i (AdjoinSimple.gen ℚ f)
  linear : ∀ i, d = 1 → LinearBlock (point i)
  pos : 0 < d
  nonzero : f ≠ 0
  integral : IsDNumber f

namespace Orbit

omit [Fintype I] in
theorem exists_orbit (h : IsDNumber f) (ne : f ≠ 0) (hd : 0 < d)
    {p : R} (bp : Block p) (tp : B.complexTrace p = d / f) (lp : d = 1 → LinearBlock p) :
    Nonempty (Orbit B f d) := by
  choose σ hs using extend_complex_embedding ℚ⟮f⟯
  refine ⟨fun i => act (σ i).toRingEquiv p,fun i =>
    bp.transport _ (σ i).toRingEquiv (act_smul _),?_,?_,hd,ne,h⟩
  · intro i
    rw [act_trace,tp,map_div₀,map_natCast]
    exact congrArg ((d:ℂ) / ·) (hs i (g))
  · intro i e
    exact Block.linear_transport (lp e) _ (σ i).toRingEquiv (act_smul _)

variable (P : Orbit B f d)

omit [Fintype I] [FiniteDimensional ℚ ℚ⟮f⟯] in
theorem gen_ne (P : Orbit B f d) (i : J) : i (g) ≠ 0 := by
  apply (map_ne_zero i).mpr
  exact fun h => P.nonzero (congrArg Subtype.val h)

omit [Fintype I] [FiniteDimensional ℚ ℚ⟮f⟯] in
theorem injective (P : Orbit B f d) : Function.Injective P.point := by
  intro i j e
  have a := congrArg B.complexTrace e
  rw [P.trace,P.trace,div_eq_div_iff (P.gen_ne i) (P.gen_ne j)] at a
  have eq := (mul_left_cancel₀ (Nat.cast_ne_zero.mpr P.pos.ne') a).symm
  apply adjoin_algHom_ext ℚ
  rintro x (rfl : x = f)
  exact eq

omit [FiniteDimensional ℚ ℚ⟮f⟯] in
theorem positive (P : Orbit B f d) (i : J) :
    ∃ r : ℝ, 0 < r ∧ B.complexTrace (P.point i) = (r:ℂ) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let := Module.Finite.of_basis (B.basis.baseChange ℂ)
  exact B.complexTrace_positive.positive_of_idempotent (P.block i).idem (P.block i).ne

theorem exhaust (P : Orbit B f d) (hu : B.IsUnital) (small : SmallPowers f 1) :
    d = 1 ∧ ∑ i, P.point i = 1 := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let := Module.Finite.of_basis (B.basis.baseChange ℂ)
  obtain ⟨z,hz⟩ := trace_integral P.integral P.nonzero small
  simp only [pow_one] at hz
  have e : ∑ i, B.complexTrace (P.point i) = (d:ℂ)*z := by
    simp only [P.trace,div_eq_mul_inv,← Finset.mul_sum,hz]
  have a : 0 < (∑ i, B.complexTrace (P.point i)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    obtain ⟨r,hr,e⟩ := P.positive i
    rwa [e,Complex.ofReal_re]
  rw [e,← Int.cast_natCast,← Int.cast_mul,Complex.intCast_re] at a
  have bound : (1:ℤ) ≤ d * z := by exact_mod_cast (show (0:ℤ)<d*z by exact_mod_cast a)
  have full := Block.exhaust P.block P.injective B.complexTrace_positive (unit_trace B hu)
    (by rw [e,← Int.cast_natCast,← Int.cast_mul,Complex.intCast_re];exact_mod_cast bound)
  refine ⟨?_,full⟩
  rw [← map_sum,full,unit_trace B hu] at e
  have iz : (d:ℤ) ∣ 1 := ⟨z,by exact_mod_cast e⟩
  have nat : d ∣ 1 := by exact_mod_cast iz
  exact Nat.dvd_one.mp nat

theorem rank (P : Orbit B f d) (hu : B.IsUnital) (h : SmallPowers f 1) :
    Fintype.card I = degree f := by
  obtain ⟨hd,full⟩ := P.exhaust hu h
  have e := Block.dimension P.block P.injective full (fun i => P.linear i hd)
  rwa [← Module.finrank_eq_card_basis (B.basis.baseChange ℂ),degree_finrank P.integral.choose,
    ← AlgHom.card ℚ _ ℂ]

theorem comm (P : Orbit B f d) (hu : B.IsUnital) (h : SmallPowers f 1) (x y : A) :
    x*y = y*x := by
  obtain ⟨hd,full⟩ := P.exhaust hu h
  have e := Block.commutative P.block full (fun i => P.linear i hd)
    ((1:ℂ) ⊗ₜ[ℤ] x) ((1:ℂ) ⊗ₜ[ℤ] y)
  rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul] at e
  apply B.basis.ext_elem
  intro i
  have v := congrArg ((B.basis.baseChange ℂ).coord i) e
  simpa using v

theorem conjugate (P : Orbit B f d) (hu : B.IsUnital) (h : SmallPowers f 1)
    {p : R} (bp : Block p) {n : ℕ} {y : ℂ} (tp : B.complexTrace p = n / y)
    (lp : LinearBlock p → n = 1) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ f = y := by
  obtain ⟨hd,full⟩ := P.exhaust hu h
  obtain ⟨i,rfl⟩ := Block.occurs P.block bp full
  rw [P.trace,hd,lp (P.linear i hd),Nat.cast_one,one_div,one_div,inv_inj] at tp
  obtain ⟨σ,hs⟩ := extend_complex_embedding ℚ⟮f⟯ i
  exact ⟨σ,(hs (g)).trans tp⟩

/-- A nontrivial reciprocal orbit cannot have integral first and second moments. -/
theorem large_power (P : Orbit B f d) (hu : B.IsUnital) (deg : 1 < degree f) :
    ¬ SmallPowers f 2 := by
  intro h
  have small : SmallPowers f 1 := fun p hp => by have := h p hp; omega
  obtain ⟨hd,full⟩ := P.exhaust hu small
  have card : 1 < Fintype.card (J) := by
    rw [AlgHom.card,← degree_finrank P.integral.choose]
    exact deg
  let := Fintype.one_lt_card_iff_nontrivial.mp card
  choose r hr e using P.positive
  have sum : ∑ i, r i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simp only [← e,← map_sum,full,unit_trace B hu]
  have lt (i : J) : r i < 1 := by
    obtain ⟨j,hj⟩ := exists_ne i
    have a := Finset.sum_pos (s := Finset.univ.erase i) (fun k _ => hr k)
      ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ r (Finset.mem_univ i)] at sum
    linarith
  obtain ⟨z,hz⟩ := trace_integral P.integral P.nonzero h
  have b : ∑ i, r i ^ 2 = (z:ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← e,P.trace,hd,Nat.cast_one,one_div,
      Complex.ofReal_intCast,hz]
  have a : (0:ℝ) < ∑ i, r i^2 :=
    Finset.sum_pos (fun i _ => pow_pos (hr i) _) Finset.univ_nonempty
  have l : ∑ i, r i^2 < ∑ i, r i := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun i _ => by nlinarith [hr i,lt i]
  rw [b] at a
  rw [b,sum] at l
  exact (show (0:ℤ) < z by exact_mod_cast a).not_ge
    (Int.lt_add_one_iff.mp (by exact_mod_cast l))

end Orbit

end CatLib.Codegree
