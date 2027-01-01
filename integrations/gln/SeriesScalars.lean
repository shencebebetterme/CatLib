/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:31:24 +08:00
-/
import integrations.gln.FiniteComparison

/-! # Scalars on the finite coefficient quotients

The large coefficient place need only respect the usual ℓ-adic
valuation on algebraic numbers. The scalar map below extends that
restriction and factors through the ordinary ℓ-adic residue field.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory Deformation IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem residue_integral {A : Type} [CommRing A] [CharP A ℓ] [Algebra (ZMod ℓ) A]
    (f : PadicAlgClosureIntegers₅ ℓ →+* A) (x) : IsIntegral (ZMod ℓ) (f x) := by
  apply IsIntegral.map_of_comp_eq PadicInt.toZMod f _ (Algebra.IsIntegral.isIntegral x)
  have zero (g : ℤ_[ℓ] →+* A) (x : ℤ_[ℓ]) : g x = (x.appr 1 : A) := by
    obtain ⟨y,e⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 x)
    have h := congrArg g e
    rw [map_sub,map_natCast,map_mul,map_pow,map_natCast,CharP.cast_eq_zero A ℓ,pow_one,
      zero_mul,sub_eq_zero] at h
    exact h
  exact RingHom.ext fun x => (zero _ x).trans (zero _ x).symm

private theorem extend_image {B A L : Type} [CommRing B] [CommRing A] [IsDomain A] [Field L]
    [IsAlgClosed L] [CharP A ℓ] [Algebra (ZMod ℓ) A]
    (i : B →+* A) (j : B →+* L) (ker : ∀ x, j x = 0 ↔ i x = 0)
    (alg : ∀ x : A, IsIntegral (ZMod ℓ) x) :
    ∃ g : A →+* L, ∀ x, g (i x) = j x := by
  let f := i.rangeRestrict
  have h (x) : j x = 0 ↔ f x = 0 := (ker x).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  let g := f.liftOfSurjective i.rangeRestrict_surjective
    ⟨j,fun x e => (h x).mpr e⟩
  have e (x) : g (f x) = j x := RingHom.liftOfSurjective_comp_apply _ _ _ x
  have inj : Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a
    obtain ⟨x,rfl⟩ := i.rangeRestrict_surjective a
    exact fun b => (h x).mp ((e x).symm.trans b)
  let _ := g.toAlgebra
  have : FaithfulSMul i.range L := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  have : Algebra.IsIntegral i.range A := by
    refine ⟨fun x => ?_⟩
    exact IsIntegral.map_of_comp_eq (ZMod.castHom (dvd_refl ℓ) i.range) (RingHom.id A)
      (Subsingleton.elim _ _) (alg x)
  let u : A →ₐ[i.range] L := IsAlgClosed.lift
  exact ⟨u.toRingHom,fun x => (u.commutes (f x)).trans (e x)⟩

open OmExR
/-- On algebraic integral inputs the maps agree before truncation.
No agreement on transcendental ℓ-adic numbers is required. -/
theorem Compatible.scalars {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
    (h : Compatible s) :
    ∃ u : PadicAlgClosureIntegers₅ ℓ →+* seriesOrder ℓ,
      ∀ x : PadicAlgClosureIntegers₅ ℓ, IsAlgebraic ℚ (x : PadicAlgCl ℓ) → (u x : SeriesClosure ℓ) = s.val x := by
  let f : PadicAlgClosureIntegers₅ ℓ →+* TeichmullerResidueField ℓ :=
    (residue (OO ℓ)).comp (Subring.inclusion (show
      (PadicAlgClosureIntegers₅ ℓ).toSubring ≤ (OO ℓ).toSubring from
        fun x hx => (mem_padicIntegers_iff_norm_le_one₇ ℓ x).mpr (FiniteImageExtension.ob ⟨x,hx⟩)))
  let B := (algebraicClosure ℚ (PadicAlgCl ℓ)).toSubalgebra.toSubring.comap
    (PadicAlgClosureIntegers₅ ℓ).val.toRingHom
  have alg (x : B) : IsAlgebraic ℚ ((x.val : PadicAlgClosureIntegers₅ ℓ) : PadicAlgCl ℓ) :=
    mem_algebraicClosure_iff.mp x.2
  let i := f.rangeRestrict.comp B.subtype
  let j : B →+* SeriesClosure ℓ := s.map.comp
    (((PadicAlgClosureIntegers₅ ℓ).val.toRingHom.comp B.subtype).codRestrict s.O
      (fun x => (h _ (alg x) (FiniteImageExtension.ob x.val)).1))
  have eq (x : B) : j x = s.val x.val :=
    (Specialization.apply (s := s) (h _ (alg x) (FiniteImageExtension.ob x.val)).1).symm
  have ker (x) : j x = 0 ↔ i x = 0 := by
    rw [eq,(h _ (alg x) (FiniteImageExtension.ob x.val)).2]
    exact (res_eq_zero ℓ ⟨x.val,(mem_padicIntegers_iff_norm_le_one₇ ℓ _).mpr (FiniteImageExtension.ob x.val)⟩).symm.trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  let _ : Algebra (ZMod ℓ) f.range := (ZMod.castHom (dvd_refl ℓ) f.range).toAlgebra
  obtain ⟨g,e⟩ := extend_image (ℓ := ℓ) i j ker (fun x => by
    obtain ⟨y,rfl⟩ := f.rangeRestrict_surjective x
    exact residue_integral f.rangeRestrict y)
  let v := g.comp f.rangeRestrict
  have b (x) : v x ∈ seriesOrder ℓ := by
    have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod ℓ) (SeriesClosure ℓ)) ℓ
      (Fact.out : ℓ.Prime).ne_zero
    apply Deformation.series_integral
    exact IsIntegral.map_of_comp_eq
      ((algebraMap (Series ℓ) (seriesOrder ℓ)).comp PowerSeries.C)
      (RingHom.id (SeriesClosure ℓ)) (Subsingleton.elim _ _) (residue_integral v x)
  refine ⟨v.codRestrict (seriesOrder ℓ).toSubring b,fun x hx => ?_⟩
  let y : B := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  exact (e y).trans (eq y)

open Lean in
run_cmd do
  for name in [``residue_integral, ``Compatible.scalars] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
