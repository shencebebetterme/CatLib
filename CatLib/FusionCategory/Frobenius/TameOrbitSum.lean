/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:38:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalInertiaPowers

/-! # Inertia-invariant orbit sums with a prescribed order -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open IsLocalRing

variable {F E : Type} [Field F] [Field E] [Algebra F E] {V : ValuationSubring E}
    {p m : ℕ} {x t : E}

open MulAction

theorem finite_action {G X : Type} [Group G] [MulAction G X] [Fact p.Prime]
    {x : X} (fin : (orbit G x).Finite) (cop : p.Coprime m)
    (fix : ∀ g : G, (g^m) • x = x) :
    ∃ (I : Type) (_ : Fintype I) (g : I → G), ¬p ∣ Fintype.card I ∧
      ∀ h : G, ∃ e : Equiv.Perm I, ∀ i, (h*g i) • x = g (e i) • x := by
  let O := orbit G x
  let _ := fin.fintype
  let f := toPermHom G O
  let _ := Fintype.ofFinite f.range
  have pow (a : f.range) : a^m = 1 := by
    obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective a
    rw [← map_pow]
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨y,hy⟩
    obtain ⟨u,rfl⟩ := mem_orbit_iff.mp hy
    apply Subtype.ext
    change g^m • u • x = u • x
    have t := congrArg (u • ·) (fix (u⁻¹ * g * (u⁻¹)⁻¹))
    rwa [conj_pow,inv_inv,← mul_smul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_smul] at t
  have nd : ¬p ∣ Fintype.card f.range := by
    intro d
    obtain ⟨a,e⟩ := exists_prime_orderOf_dvd_card p d
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp cop (e ▸ orderOf_dvd_of_pow_eq_one (pow a))
  choose g hg using f.rangeRestrict_surjective
  refine ⟨f.range,inferInstance,g,nd,fun h => ⟨Equiv.mulLeft (f.rangeRestrict h),fun i => ?_⟩⟩
  have eq : f.rangeRestrict (h*g i) = f.rangeRestrict (g (f.rangeRestrict h * i)) := by
    rw [map_mul,hg,hg]
  exact congrArg (fun z : f.range => (z.val (⟨x,mem_orbit_self _⟩ : O)).val) eq

variable [Fact p.Prime] [CharP E p]

theorem orbit_sum (cop : p.Coprime m) (pos : 0 < m) (nz : x ≠ 0) (sep : IsSeparable F x)
    (fix : ∀ g : stabilizing F V, (g.val^m) x = x) :
    ∃ y, IsSeparable F y ∧ (∀ g : stabilizing F V, g.val y = y) ∧
      V.valuation y = V.valuation x ^ m := by
  have fin : (orbit (stabilizing F V) x).Finite := (Polynomial.rootSet_finite (minpoly F x) E).subset
    (by
      intro y hy
      obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hy
      exact (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero sep.isIntegral)).mpr
        (minpoly.aeval_algHom F g.val.toAlgHom x))
  obtain ⟨I,_,g,nd,perm⟩ := finite_action fin cop (fun g => fix g)
  let a (i) := (g i).val (x^m)
  refine ⟨∑ i, a i,?_,fun h => ?_,?_⟩
  · apply mem_separableClosure_iff.mp
    refine (separableClosure F E).sum_mem fun i _ => ?_
    unfold a
    rw [map_pow]
    exact pow_mem (mem_separableClosure_iff.mpr (sep.map (g i).val.toAlgHom
      (g i).val.injective)) _
  · obtain ⟨e,he⟩ := perm h
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have t : h.val ((g i).val x) = (g (e i)).val x := he i
    simp only [a,map_pow,t]
  choose b r e using fun i => leading_power (g i) pos (fix _) nz
  have v : (∑ i, b i : V).val * x^m = ∑ i, a i := by
    change V.toSubring.subtype _ * x^m = _
    rw [map_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => e i
  have : CharP V p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (Subtype.ext (CharP.cast_eq_zero E p))
  have : CharP (ResidueField V) p := CharP.of_ringHom_of_ne_zero (residue V) p
    (Fact.out : p.Prime).ne_zero
  have u : IsUnit (∑ i, b i) := by
    rw [← residue_ne_zero_iff_isUnit,map_sum]
    simpa [r,CharP.cast_eq_zero_iff (ResidueField V) p] using nd
  rw [← v,map_mul,(V.valuation_eq_one_iff _).mp u,one_mul,map_pow]

end Axis

end CatLib.Frobenius.External.Companion.Specialization
