/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:08:54 +08:00
-/
import AnabelianGeometry.Foundations.Valuations.FormalArcs.ExistsArc
import AnabelianGeometry.Foundations.Valuations.Specialization.MaximalIdeals

/-! # Valuations with finite residue on an affine open

Choose a closed point in the smooth locus and use an injective formal
arc there. No bound on the dimension of the open is required.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
namespace Valuations

variable {K L : Type} [Field K] [Field L]

def restrict (f : K →+* L) (V : ValuationSubring K) (W : ValuationSubring L)
    (h : ∀ a, f a ∈ W ↔ a ∈ V) : V →+* W :=
  f.restrict V W fun x hx => (h x).mpr hx

theorem local_restrict (f : K →+* L) (V : ValuationSubring K) (W : ValuationSubring L)
    (h : ∀ a, f a ∈ W ↔ a ∈ V) : IsLocalHom (restrict f V W h) := by
  constructor
  intro x
  contrapose
  rw [← mem_nonunits_iff,← mem_nonunits_iff]
  change x ∈ maximalIdeal V → restrict f V W h x ∈ maximalIdeal W
  rw [ValuationSubring.valuation_lt_one_iff,ValuationSubring.valuation_lt_one_iff]
  exact (lt_of f h x).mpr

def residueMap (f : K →+* L) (V : ValuationSubring K) (W : ValuationSubring L)
    (h : ∀ a, f a ∈ W ↔ a ∈ V) : ResidueField V →+* ResidueField W :=
  letI := local_restrict f V W h
  ResidueField.map (restrict f V W h)

theorem residueMap_apply (f : K →+* L) (V : ValuationSubring K) (W : ValuationSubring L)
    (h : ∀ a, f a ∈ W ↔ a ∈ V) (a : V) :
    residueMap f V W h (residue V a) = residue W (restrict f V W h a) := rfl

theorem finite_below (f : K →+* L) (W : ValuationSubring L) [Finite (ResidueField W)] :
    Finite (ResidueField (W.comap f)) :=
  Finite.of_injective _ (residueMap f _ W (fun _ => Iff.rfl)).injective

theorem arc (k A : Type) [Field k] [Finite k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (i : A →+* PowerSeries F),
      Function.Injective i := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.IsSmoothAt k (⊥ : Ideal A) := by
    have : IsLocalization (⊥ : Ideal A).primeCompl (FractionRing A) := by
      rw [Ideal.primeCompl_bot]
      infer_instance
    have : Algebra.EssFiniteType A (FractionRing A) := .of_isLocalization _ (nonZeroDivisors A)
    have : Algebra.EssFiniteType k (FractionRing A) := .comp k A _
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal A).primeCompl (FractionRing A) _).restrictScalars k)
  obtain ⟨a,ha,s⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A)
  let B := Localization.Away a
  have : IsDomain B := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  have := Module.finite_of_finite k (M := B ⧸ m)
  let z := (Ideal.Quotient.mkₐ k m).comp (IsScalarTower.toAlgHom k A B)
  have nz : z a ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit a (S := B)).map (Ideal.Quotient.mk m)).ne_zero
  obtain ⟨i,inj,-⟩ := SmoothArcExistence.exists_arc k A a ha _ z nz
  exact ⟨_,inferInstance,inferInstance,i,inj⟩


theorem arc_valuation (k : Type) [Field k] [Finite k] {A : Type} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (d : A) (hd : d ≠ 0) :
    ∃ V : ValuationSubring (FractionRing A), Finite (ResidueField V) ∧
      (∀ a : A, algebraMap A _ a ∈ V) ∧ (algebraMap A _ d)⁻¹ ∈ V := by
  let B := Localization.Away d
  have : IsDomain B := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  obtain ⟨F,_,_,i,inj⟩ := arc k B
  let R := PowerSeries F
  let L := FractionRing R
  let W := (ValuationRing.valuation R L).valuationSubring
  have mem (x : R) : algebraMap R L x ∈ W :=
    (ValuationRing.mem_integer_iff R L _).mpr ⟨x,rfl⟩
  let u := (algebraMap R L).codRestrict W mem
  have bij : Function.Bijective u := by
    refine ⟨fun x y e => IsFractionRing.injective R L (congrArg Subtype.val e),?_⟩
    intro x
    obtain ⟨a,e⟩ := (ValuationRing.mem_integer_iff R L x).mp x.property
    exact ⟨a,Subtype.ext e⟩
  let e := (ResidueField.mapEquiv (RingEquiv.ofBijective u bij)).symm.trans
    PowerSeries.residueFieldOfPowerSeries
  have : Finite (ResidueField W) := Finite.of_injective e e.injective
  let a := (algebraMap R L).comp (i.comp (algebraMap A B))
  have h : Function.Injective a := (IsFractionRing.injective R L).comp
    (inj.comp (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hd)))
  let j : FractionRing A →+* L := IsFractionRing.lift h
  refine ⟨W.comap j,finite_below j W,fun x => ?_,?_⟩
  · rw [ValuationSubring.mem_comap, show j (algebraMap A _ x) = a x from
      IsFractionRing.lift_algebraMap h x]
    exact mem _
  rw [ValuationSubring.mem_comap,map_inv₀,show j (algebraMap A _ d) = a d from
    IsFractionRing.lift_algebraMap h d]
  obtain ⟨v,hv⟩ := (IsLocalization.Away.algebraMap_isUnit d (S := B)).exists_right_inv
  have he : a d * algebraMap R L (i v) = 1 := by
    change algebraMap R L (i _) * algebraMap R L (i v) = 1
    rw [← map_mul,← map_mul,hv,map_one,map_one]
  rw [← eq_inv_of_mul_eq_one_right he]
  exact mem _

end Valuations
end CatLib.Frobenius.Gln
