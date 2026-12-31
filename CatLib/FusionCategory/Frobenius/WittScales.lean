/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:43:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CofinalGauss
public import CatLib.FusionCategory.Frobenius.ComplexWitt
public import CatLib.FusionCategory.Frobenius.ShrinkingReduction

/-! # The vertical valuation above the Witt vector ring -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing WittVector
open CatLib.Frobenius.External.Companion.Specialization.Witt
attribute [local instance] witt_zero

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra (W p k) ℂ] {V : ValuationSubring ℂ}
    (s : ∀ x, algebraMap (W p k) ℂ x ∈ V)

include s

omit [CharP k p] [PerfectRing k p] in
def witMap : W p k →+* V := (algebraMap (W p k) ℂ).codRestrict V.toSubring s

theorem wit_size {x : W p k} (n : x ≠ 0) :
    ∃ i : ℕ, V.valuation (algebraMap (W p k) ℂ x) = V.valuation p ^ i := by
  obtain ⟨i,u,rfl⟩ := exists_eq_pow_p_mul' x n
  have d := (V.valuation_eq_one_iff _).mp (u.isUnit.map (witMap s))
  change V.valuation (algebraMap (W p k) ℂ u.val) = 1 at d
  exact ⟨i,by rw [map_mul,map_mul,map_pow,map_pow,map_natCast,d,mul_one]⟩

variable [CharP (ResidueField V) p]

theorem wit_residue :
    ∃ e : k →+* ResidueField V, e.comp constantCoeff = (residue V).comp (witMap s) := by
  have b : RingHom.ker (constantCoeff : W p k →+* k) ≤ RingHom.ker ((residue V).comp (witMap s)) := by
    rw [ker_constantCoeff,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,
      CharP.cast_eq_zero]
  exact ⟨_,RingHom.liftOfSurjective_comp _ (constantCoeff_surjective p) ⟨_,b⟩⟩

theorem wit_infinite [Infinite k] : Infinite (ResidueField V) := by
  obtain ⟨e,_⟩ := wit_residue s
  exact Infinite.of_injective e e.injective

variable [Algebra (FractionRing (W p k)) ℂ] [IsScalarTower (W p k) (FractionRing (W p k)) ℂ]
    [Algebra.IsAlgebraic (FractionRing (W p k)) ℂ]

theorem wit_cofinal : Cofinal V := by
  have n : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have l : V.valuation (p:ℂ) < 1 := by
    have t := (V.valuation_lt_one_iff (p:V)).mp ((residue_eq_zero_iff _).mp
      (by rw [map_natCast,CharP.cast_eq_zero]))
    simpa using t
  apply cofinal_of_common_base n l
  intro x nx
  let B := W p k
  let E := FractionRing B
  obtain ⟨m,a,hm,eq⟩ := ValuedDescent.value_power
    (Algebra.IsAlgebraic.isAlgebraic (R := E) x) nx V
  obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective B a
  have nb : b ≠ 0 := by
    intro q
    rw [q,map_zero,zero_div,map_zero,map_zero] at eq
    exact pow_ne_zero m nx (V.valuation.zero_iff.mp eq)
  obtain ⟨i,r⟩ := wit_size s nb
  obtain ⟨j,u⟩ := wit_size s (nonZeroDivisors.ne_zero hc)
  refine ⟨i,j,m,hm,?_⟩
  rw [← map_pow,eq,map_div₀,map_div₀,← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply,r,u,div_mul_cancel₀ _ (pow_ne_zero _ (V.valuation.ne_zero_iff.mpr n))]

open Polynomial hiding constantCoeff ker_constantCoeff

omit [CharP (ResidueField V) p] in
theorem wit_alg (e : k →+* ResidueField V) (h : e.comp constantCoeff = (residue V).comp (witMap s)) :
    let _ := e.toAlgebra
    Algebra.IsAlgebraic k (ResidueField V) := by
  intro _
  let B := W p k
  let F := FractionRing B
  have inj : Injective (algebraMap B ℂ) := by
    rw [IsScalarTower.algebraMap_eq B F ℂ]
    exact (algebraMap F ℂ).injective.comp (IsFractionRing.injective B F)
  let _ : NormalizedGCDMonoid B := Classical.arbitrary _
  constructor
  intro x
  obtain ⟨c,rfl⟩ := residue_surjective x
  obtain ⟨f,n,r⟩ := (IsFractionRing.isAlgebraic_iff B F ℂ).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R := F) c.val)
  have root : aeval c.val f.primPart = 0 := by
    rw [f.eq_C_content_mul_primPart,map_mul,aeval_C] at r
    exact (mul_eq_zero.mp r).resolve_left (fun t =>
      n (content_eq_zero_iff.mp ((map_eq_zero_iff _ inj).mp t)))
  refine ⟨f.primPart.map constantCoeff,fun m => ?_,?_⟩
  · apply (WittVector.irreducible (k := k) p).not_isUnit
    apply f.isPrimitive_primPart
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [← Ideal.mem_span_singleton,← ker_constantCoeff,RingHom.mem_ker,← coeff_map,m,coeff_zero]
  rw [aeval_def,eval₂_map,show algebraMap k (ResidueField V) = e from rfl,h,
    ← hom_eval₂]
  have w : f.primPart.eval₂ (witMap s) c = 0 := by
    apply V.subtype_injective
    rw [hom_eval₂,map_zero]
    exact root
  rw [w,map_zero]

theorem wit_equiv [IsAlgClosed k] :
    ∃ e : ResidueField V ≃+* k, (e.toRingHom.comp (residue V)).comp (witMap s) = constantCoeff := by
  obtain ⟨e,r⟩ := wit_residue s
  let _ := e.toAlgebra
  have := wit_alg s e r
  let f := RingEquiv.ofBijective e (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  refine ⟨f.symm,RingHom.ext fun x => ?_⟩
  change f.symm (((residue V).comp (witMap s)) x) = _
  rw [← r]
  exact f.symm_apply_apply _

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
