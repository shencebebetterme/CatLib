/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:11:34 +08:00
-/
import integrations.gln.RefinedValuations

/-! # Specialization along a divisor

A flat chart over a polynomial ring sends a principal prime to
a principal prime or the generic point. All residues of the
fraction field then come from the fraction field of that center.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
namespace Valuations

variable {R D K Ω : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing D] [IsDomain D] [WfDvdMonoid D] [Algebra R D] [Module.Flat R D]
    [Field K] [Field Ω] [Algebra R K] [IsFractionRing R K]
    [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]

theorem principal_below (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Algebra R D] [Module.Flat R D] (inj : Function.Injective (algebraMap R D))
    {π : D} (hπ : Prime π) :
    ((Ideal.span {π}).under R).IsPrincipal := by
  let I : Ideal D := Ideal.span {π}
  have : I.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  by_cases h0 : I.under R = ⊥
  · change (I.under R).IsPrincipal
    rw [h0]
    infer_instance
  obtain ⟨p,hp,pr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance h0
  let P : Ideal R := Ideal.span {p}
  have : P.IsPrime := (Ideal.span_singleton_prime pr.ne_zero).mpr pr
  have le : P ≤ I.under R := (Ideal.span_singleton_le_iff_mem _).mpr hp
  suffices P = I.under R from ⟨p,this.symm⟩
  apply le.antisymm
  obtain ⟨J,hj,jp,jl⟩ := Ideal.exists_ideal_le_liesOver_of_le I le
  have m : algebraMap R D p ∈ J := by
    change p ∈ J.under R
    rw [← Ideal.over_def J P]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨n,a,nd,e⟩ := WfDvdMonoid.max_power_factor
    ((map_ne_zero_iff _ inj).mpr pr.ne_zero) hπ.irreducible
  rw [e] at m
  have v : π ∈ J := jp.mem_of_pow_mem n ((jp.mem_or_mem m).resolve_right
    (fun b => nd (Ideal.mem_span_singleton.mp (hj b))))
  rw [Ideal.over_def J P]
  exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).mpr v)

variable (W : ValuationSubring Ω) (h : ∀ r : R, algebraMap R Ω r ∈ W)

def reduce : R →+* ResidueField W :=
  (residue W).comp ((algebraMap R Ω).codRestrict W h)

omit [UniqueFactorizationMonoid R] [IsDomain R] in
theorem reduce_zero (r : R) :
    reduce W h r = 0 ↔ W.valuation (algebraMap R Ω r) < 1 := by
  rw [reduce,RingHom.comp_apply,residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  rfl

omit [IsDomain R] in
include h in
theorem denominator (f : R →+* ResidueField W) (hf : f = reduce W h)
    (pr : (RingHom.ker f).IsPrincipal) (x : W) (a b : R) (hb : b ≠ 0)
    (e : x.val * algebraMap R Ω b = algebraMap R Ω a)
    (inj : Function.Injective (algebraMap R Ω)) :
    ∃ a b : R, f b ≠ 0 ∧ residue W x * f b = f a := by
  induction b using (wellFounded_dvdNotUnit (α := R)).induction generalizing a with
  | _ b ih =>
    have m : residue W x * f b = f a := by
      rw [hf]
      exact (map_mul (residue W) x ((algebraMap R Ω).codRestrict W h b)).symm.trans
        (congrArg (residue W) (Subtype.ext e))
    by_cases u : f b = 0
    · obtain ⟨p,hp⟩ := pr
      change RingHom.ker f = Ideal.span {p} at hp
      have pn : ¬ IsUnit p := by
        intro t
        have m : p ∈ RingHom.ker f := hp.symm ▸ Ideal.subset_span (Set.mem_singleton _)
        exact (t.map f).ne_zero m
      have dv (z : R) (hz : f z = 0) : p ∣ z :=
        Ideal.mem_span_singleton.mp (hp ▸ (show z ∈ RingHom.ker f from hz))
      obtain ⟨b',rfl⟩ := dv b u
      obtain ⟨a',rfl⟩ := dv a (by rw [← m,u,mul_zero])
      refine ih b' ⟨right_ne_zero_of_mul hb,p,pn,mul_comm _ _⟩ a' (right_ne_zero_of_mul hb) ?_
      rw [map_mul,map_mul,mul_left_comm] at e
      exact mul_left_cancel₀ ((map_ne_zero_iff _ inj).mpr (left_ne_zero_of_mul hb)) e
    exact ⟨a,b,u,m⟩


/-- Restrict to a point on the divisor without losing any of the
inertia subgroup at its generic point. -/
theorem finite_flag (k : Type) [Field k] [Finite k] [Algebra k R] [Algebra.FiniteType k R]
    (pr : (RingHom.ker (reduce W h)).IsPrincipal)
    (d : R) (nz : reduce W h d ≠ 0) :
    ∃ T : ValuationSubring Ω, Finite (ResidueField (T.comap (algebraMap K Ω))) ∧
      (∀ r : R, algebraMap R Ω r ∈ T) ∧ (algebraMap R Ω d)⁻¹ ∈ T ∧
      ∀ g : Ω ≃+* Ω, (∀ x, g x ∈ W ↔ x ∈ W) → (∀ x ∈ W, W.valuation (g x - x) < 1) →
        (∀ x, g x ∈ T ↔ x ∈ T) ∧ ∀ x ∈ T, T.valuation (g x - x) < 1 := by
  let f := reduce W h
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  let A := R ⧸ P
  have : IsDomain A := Ideal.Quotient.isDomain P
  let m := Ideal.Quotient.mk P
  let j : R →+* FractionRing A := (algebraMap A _).comp m
  let i : FractionRing A →+* ResidueField W := IsFractionRing.lift (K := FractionRing A) (RingHom.kerLift_injective f)
  have e (r : R) : i (j r) = f r :=
    (IsFractionRing.lift_algebraMap (K := FractionRing A) (RingHom.kerLift_injective f) (m r)).trans
      (RingHom.kerLift_mk _ _)
  have dn : m d ≠ 0 := fun t => nz (Ideal.Quotient.eq_zero_iff_mem.mp t)
  obtain ⟨U,fin,mem,unit⟩ := arc_valuation k (m d) dn
  obtain ⟨V,hV⟩ := ext_ex i U
  refine ⟨refineAt W V,finite_refinement W V (algebraMap K Ω) i U hV ?_,
    fun r => ⟨h r,show f r ∈ V by rw [← e]; exact (hV _).mpr (mem _)⟩,?_,retains_inertia W V⟩
  · intro x hx
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have inj : Function.Injective (algebraMap R Ω) := by
      rw [IsScalarTower.algebraMap_eq R K Ω]
      exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
    obtain ⟨u,v,n,eq⟩ := denominator W h f rfl pr ⟨_,hx⟩ a b (nonZeroDivisors.ne_zero hb)
      (by
        dsimp only
        rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero hb))]) inj
    exact ⟨j u / j v,by rw [map_div₀,e,e,div_eq_iff n]; exact eq.symm⟩
  · have dn : algebraMap R Ω d ≠ 0 := fun t =>
      nz ((reduce_zero W h d).mpr (by simp [t]))
    have hd : (algebraMap R Ω d)⁻¹ ∈ W := by
      by_contra t
      exact nz ((reduce_zero W h d).mpr
        ((SpecializationValuationComparison.lt_iff _ _).mpr (.inr t)))
    have z : residue W ⟨_,hd⟩ = (f d)⁻¹ := eq_inv_of_mul_eq_one_right (by
      change residue W ⟨_,h d⟩ * _ = 1
      rw [← map_mul,show (⟨_,h d⟩ : W) * ⟨_,hd⟩ = 1 from Subtype.ext (mul_inv_cancel₀ dn),
        map_one])
    refine ⟨hd,?_⟩
    rw [z,← e,← map_inv₀,hV]
    exact unit

end Valuations
end CatLib.Frobenius.Gln
