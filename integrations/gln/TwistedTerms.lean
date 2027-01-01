/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:36:50 +08:00
-/
import integrations.gln.FiniteTwisting
import integrations.gln.SeriesScalars

/-! # Polynomial twists with prescribed leading terms at every depth

The auxiliary character specializes to the character of the Whittaker
frame on geometric Frobenius. The lower system can be chosen after the
frame and can vary with the depth. Each comparison also holds after
any map to a local coefficient ring, with simultaneous functional
equations and the same omitted factors before tensoring.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open FunctionFieldLFunctionRoots Deformation Cv Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [Finite k] {ℓ p r m : ℕ} [Fact ℓ.Prime]
  {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
  {w : Sat k (RatFunc k) (PadicAlgCl ℓ)}

local notation "G" => GK (RatFunc k)
local notation "S" => Tripod.cuts k

omit [Finite k] in
theorem FrameFamily.geometric_twist (B : FrameFamily k ℓ r)
    {c : G → PadicAlgClosureIntegers₅ ℓ}
    (ec : ∀ g, (c g.1 : PadicAlgCl ℓ) = ((B.character m).ρ g).val.det)
    (oc : IsOpenKernelRepresentation ⊤ (InertiaOff₂ S) (o1 c))
    (v : P k (RatFunc k)) (hv : v.1 ∉ S) :
    (c (frX v)⁻¹ : PadicAlgCl ℓ) = twistAt (B.frame m) v := by
  have : Fact B.chart.p.Prime := ⟨B.ok.1⟩
  have h := CongruenceComparison.bs B.ok B.distinct
  obtain ⟨g,hg,a⟩ := Supercuspidality.sat_ex B.ok (B.character m)
    (B.admissible m).2.1.1 v
  have y := auxCountIdentity h oc.1 (fun t ht i hi =>
    oc.2.2 i trivial ⟨t,⟨fun e => v.2.2 (ht.symm.trans (e ▸ rfl)),ht ▸ hv⟩,hi⟩)
    (CongruenceComparison.fx h v) hg
  have t : c (frX v)⁻¹ = c g.val⁻¹ := by
    have det : (o1 c (frX v)⁻¹).det = (o1 c g.val⁻¹).det := by
      rw [Matrix.det_eq_sign_charpoly_coeff,Matrix.det_eq_sign_charpoly_coeff,y]
    rw [Matrix.det_unique,Matrix.det_unique] at det
    exact det
  rw [t,show g.val⁻¹ = (g⁻¹).val from rfl,ec,Matrix.det_eq_prod_roots_charpoly,← a,
    (B.admissible m).2.2.1 v ((B.cuts m v).not.mpr hv)]
  exact Multiset.prod_singleton _

/-- Here `χ` is the same character for all lower systems and all
coefficient depths at the given set of omitted places. -/
def TwistedTerms (p : ℕ) (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ))
    (w : Sat k (RatFunc k) (PadicAlgCl ℓ)) (u n : ℕ)
    (W : MRep G (Fin u) (seriesCut ℓ n)) : Prop :=
  (∀ v, (W (frX v)⁻¹).charpoly =
    (((w v).map fun x => X - C (s.entry x)).prod).map (seriesReduce ℓ n)) ∧
  ∀ T : ValuationSubringSet (RatFunc k), T.Finite → Disjoint T S → (∃ V ∈ T, V ≠ ⊤) →
    ∃ χ : G → seriesOrder ℓ,
      (∀ v : P k (RatFunc k), v.1 ∉ S →
        (χ (frX v)⁻¹ : SeriesClosure ℓ) = s.val (twistAt F v)) ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] (φ : seriesCut ℓ n →+* R)
        (d : ℕ) (σ : MatrixValuedFunction G R d),
      IsOpenKernelRepresentation ⊤ (InertiaOff₂ T) σ →
      let W' := fun g => φ.mapMatrix (W g)
      let M := sc (φ ∘ seriesReduce ℓ n ∘ χ) σ
      PolynomialComparison p (T ∪ S) M W' ∧ JointEquation p T S M W'

theorem FrameFamily.twisted_terms [CharP k p] (B : FrameFamily k ℓ r) (hs : Compatible s) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n u (w : Sat k (RatFunc k) (PadicAlgCl ℓ)),
    FiniteData s p u (n+1) w → ∃ W : MRep G (Fin u) (seriesCut ℓ (n+1)),
      IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ WildInertiaOver p S) W ∧
      (∀ g, (W g).det = 1) ∧ TwistedTerms p s (B.frame m) w u (n+1) W := by
  have e : B.chart.p = p := CharP.eq k (Supercuspidality.chp B.ok) ‹CharP k p›
  subst p
  obtain ⟨b,h⟩ := B.uniform_twisting
  obtain ⟨j,compat⟩ := hs.scalars
  refine ⟨b,fun m hm n u w data => ?_⟩
  obtain ⟨W,ow,dt,pol⟩ := data
  refine ⟨W,ow,dt,pol,fun T ft dj nz => ?_⟩
  obtain ⟨c,ec,oc,t⟩ := h m hm T ft dj nz
  refine ⟨j ∘ c,fun v hv => ?_,fun R _ _ φ d σ hσ => ?_⟩
  · have a := B.geometric_twist ec oc v hv
    have alg : IsAlgebraic ℚ (c (frX v)⁻¹ : PadicAlgCl ℓ) := by
      rw [a]
      obtain ⟨l,hl,z⟩ := twist_order (B.admissible m).1
      apply IsIntegral.isAlgebraic
      apply IsIntegral.of_pow hl
      rw [z]
      exact isIntegral_one
    exact (compat _ alg).trans (congrArg s.val a)
  · have := cut_characteristic ℓ n
    let _ := (φ.comp ((seriesReduce ℓ (n+1)).comp j)).toAlgebra
    let W' : MRep G (Fin u) R := φ.mapMatrix.toMonoidHom.comp W
    have om : IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ WildInertiaOver B.chart.p S) W' := by
      refine ⟨⟨map_one W',fun g _ h _ => map_mul W' g h⟩,?_,fun g hg v => ?_⟩
      · have ok := ow.2.1
        simp only [Subgroup.mem_top,true_and] at ok ⊢
        apply Subgroup.isOpen_mono (H₁ := W.ker) (H₂ := W'.ker) _ ok
        intro g hg
        change φ.mapMatrix (W g) = 1
        rw [MonoidHom.mem_ker.mp hg,map_one]
      · change φ.mapMatrix (W g) = 1
        rw [ow.2.2 g hg v,map_one]
    have det (g : G) : (W' g).det = 1 := by
      change (φ.mapMatrix (W g)).det = 1
      rw [← RingHom.map_det,dt,map_one]
    have nil : IsNilpotent (ℓ : R) :=
      ⟨1,by rw [pow_one,← map_natCast φ,CharP.cast_eq_zero _ ℓ,map_zero]⟩
    exact t R nil d u σ W' hσ om det

open Lean in
run_cmd do
  for name in [``FrameFamily.geometric_twist, ``FrameFamily.twisted_terms] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
