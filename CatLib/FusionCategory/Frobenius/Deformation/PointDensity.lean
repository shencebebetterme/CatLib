/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:23:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PadicPoint

/-! # Density of ℓ-adic points on every component of the generic fibre
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [IsAdicComplete (maximalIdeal R) R]

structure TestPoint (R : Type*) [CommRing R] [IsLocalRing R] (ℓ : ℕ) [Fact ℓ.Prime] where
  eval : R →+* PadicAlgCl ℓ
  bound : ∀ x, ‖eval x‖ ≤ 1
  small : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ x ∈ maximalIdeal R ^ n, ‖eval x‖ < ε

theorem point_on {q : Ideal R} [q.IsPrime] (h : Curve (R ⧸ q)) (ne : (ℓ : R) ∉ q) :
    ∃ φ : TestPoint R ℓ, ∀ x, φ.eval x = 0 ↔ x ∈ q := by
  let π := Ideal.Quotient.mk q
  let := (π.comp (padic R ℓ)).toAlgebra
  have := finite_residue π Ideal.Quotient.mk_surjective
  have u := residue_quotient (ℓ := ℓ) π Ideal.Quotient.mk_surjective
  have v : (ℓ : R ⧸ q) ≠ 0 := by
    rw [← map_natCast π]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp ne
  obtain ⟨f,inj,b⟩ := h.embedding (residue_ell (ℓ := ℓ)) v
  refine ⟨⟨f.comp π,fun x => b _,?_⟩, fun x =>
    (map_eq_zero_iff f inj).trans Ideal.Quotient.eq_zero_iff_mem⟩
  intro ε he
  obtain ⟨r,d⟩ := exists_pow_lt_of_lt_one he (External.Companion.padic_small ℓ)
  obtain ⟨n,t⟩ := h _ v
  have a : Ideal.map π (maximalIdeal R ^ (n * r)) ≤ Ideal.span {(ℓ : R ⧸ q)^r} := by
    rw [Ideal.map_pow,pow_mul,← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono ((Ideal.pow_right_mono (map_maximalIdeal_le π) n).trans t) r
  refine ⟨n*r,fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp
    (show π x ∈ Ideal.span {(ℓ : R ⧸ q)^r} from Ideal.map_le_iff_le_comap.mp a hx)
  rw [RingHom.comp_apply,hc,map_mul,map_pow,map_natCast,norm_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (b c)) d

theorem dense {p : Ideal R} [hp : p.IsPrime] (ne : (ℓ : R) ∉ p) {x : R}
    (h : ∀ φ : TestPoint R ℓ, φ.eval x = 0) : x ∈ p := by
  by_contra z
  obtain ⟨q,hq,_,k,c⟩ := through (hp.mul_notMem ne z)
    ((maximalIdeal R).mul_mem_right x (residue_ell (ℓ := ℓ)))
  obtain ⟨f,hf⟩ := point_on c (show (ℓ : R) ∉ q from
    fun u => k (q.mul_mem_right _ u))
  exact k (q.mul_mem_left _ ((hf x).mp (h f)))

end CatLib.Frobenius.Deformation
