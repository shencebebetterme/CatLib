/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:28:32 +08:00
-/
import integrations.gln.IndicatorDerivative

/-! # Smooth neighborhoods detecting point inertia

For a finite quotient choose a standard étale neighborhood over
the geometric base. Its Galois group has exactly the image of the
point stabilizer in that quotient. We also keep flatness over the
original base and the embedding in the local ring of the point.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Geometric
open Polynomial SpecializationOpenStabilizer SpecializationCoordinateChart

variable {R S k L Q : Type} [CommRing R] [IsDomain R] [Field L] [Group Q]
local notation "Ω" => FractionFieldClosure R
local notation "Ints" => LocalSystemEquidistribution.Ab R

structure Neighborhood (y : Ints →+* L) (f : G0 R →* Q) where
  C : Type
  [ring : CommRing C]
  [dom : IsDomain C]
  [constants : Algebra L C]
  [smooth : Algebra.Smooth L C]
  [base : Algebra R C]
  [flat : Module.Flat R C]
  [chart : Algebra C Ω]
  [tower : IsScalarTower R C Ω]
  [faithful : FaithfulSMul C Ω]
  [alg : Algebra.IsAlgebraic C Ω]
  lift : (Ω ≃ₐ[C] Ω) →* G0 R
  agreement : ∀ g x, (lift g).val x = g x
  covers : inertia y ≤ lift.range
  image : ∀ g, f (lift g) ∈ (inertia y).map f
  localize : ∀ U : Subring Ω, (∀ x : Ints, x.val ∈ U) →
    (∀ x : Ints, y x ≠ 0 → x.val⁻¹ ∈ U) → ∀ c : C, algebraMap C Ω c ∈ U

attribute [instance] Neighborhood.ring Neighborhood.dom Neighborhood.constants
    Neighborhood.smooth Neighborhood.base Neighborhood.flat Neighborhood.chart
    Neighborhood.tower Neighborhood.faithful Neighborhood.alg

private theorem build_neighborhood (C : Type) [CommRing C] [IsDomain C] [Algebra L C]
    [Algebra.Smooth L C] [Algebra R C] [Module.Flat R C] [Algebra C (FractionFieldClosure R)]
    [IsScalarTower R C (FractionFieldClosure R)] [FaithfulSMul C (FractionFieldClosure R)]
    (y : Ints →+* L) (f : G0 R →* Q)
    (geo : ∀ g : FractionFieldGaloisGroup R,
      (∀ x : C, g (algebraMap C Ω x) = algebraMap C Ω x) → Geo g)
    (inp : ∀ g ∈ inertia y, ∀ c : C, g.val (algebraMap C Ω c) = algebraMap C Ω c)
    (img : ∀ g : G0 R, (∀ c : C, g.val (algebraMap C Ω c) = algebraMap C Ω c) →
      f g ∈ (inertia y).map f)
    (mem : ∀ U : Subring Ω, (∀ x : Ints, x.val ∈ U) →
      (∀ x : Ints, y x ≠ 0 → x.val⁻¹ ∈ U) → ∀ c : C, algebraMap C Ω c ∈ U) :
    Nonempty (Neighborhood y f) := by
  have : Algebra.IsAlgebraic R Ω := isAlgebraic_fractionField_closure
  have : Algebra.IsAlgebraic C Ω := Algebra.IsAlgebraic.extendScalars (R := R) (fun x z h =>
    inj (by rw [IsScalarTower.algebraMap_apply R C _,h,← IsScalarTower.algebraMap_apply R C _]))
  let a (g : Ω ≃ₐ[C] Ω) : FractionFieldGaloisGroup R :=
    AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
      obtain ⟨r,s,-,rfl⟩ := IsFractionRing.div_surjective (A := R) x
      simp only [AlgEquiv.coe_toRingEquiv,map_div₀,
        ← IsScalarTower.algebraMap_apply R (FractionRing R) Ω,
        IsScalarTower.algebraMap_apply R C Ω,g.commutes]
  let l : (Ω ≃ₐ[C] Ω) →* G0 R := MonoidHom.mk'
    (fun g => ⟨a g,geo _ (g.commutes)⟩) (fun _ _ => rfl)
  refine ⟨{
    C := C
    lift := l
    agreement := fun _ _ => rfl
    covers := ?_
    image := fun g => img (l g) g.commutes
    localize := mem }⟩
  intro g hg
  exact ⟨AlgEquiv.ofRingEquiv (f := g.val.toRingEquiv) (inp _ hg),rfl⟩


theorem of_polynomials (S : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Algebra R S] [Module.Flat R S] [Algebra.IsIntegral R S]
    [Algebra L S] [Algebra.Smooth L S]
    (i : S →ₐ[R] Ω) (hi : Function.Injective i)
    (geo : ∀ g : FractionFieldGaloisGroup R, (∀ x : S, g (i x) = i x) → Geo g)
    (invariant : ∀ g : G0 R, ∀ x : S, g.val (i x) = i x)
    (y : Ints →+* L) (sec : ∀ c : L, ∃ x : Ints, y x = c ∧ ∀ g : G0 R, act g x = x)
    (f : G0 R →* Q) (o : IsOpen (f.ker : Set (G0 R))) :
    Nonempty (Neighborhood y f) := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R S Ω := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : FaithfulSMul S Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : Module.IsTorsionFree S Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  obtain ⟨b,st,sep,u,eu,uy⟩ := simple_indicator S geo y sec f o
  have nz : u.val ≠ 0 := fun e => uy (by rw [show u = 0 from Subtype.ext e,map_zero])
  obtain ⟨C,_,_,j,et,inj,⟨r,er⟩,form⟩ := Affine.root_localization
    (IsIntegral.tower_top (A := S) b.property) (eu ▸ nz)
  let := j.toRingHom.toAlgebra
  let := ((algebraMap S C).comp (algebraMap R S)).toAlgebra
  let := ((algebraMap S C).comp (algebraMap L S)).toAlgebra
  have : IsScalarTower R S C := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L S C := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S C Ω := .of_algebraMap_eq fun x => (j.commutes x).symm
  have : IsScalarTower R C Ω := .to₁₃₄ R S C _
  have : IsDomain C := inj.isDomain j.toRingHom
  have : FaithfulSMul C Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  have : Module.Flat R C := Module.Flat.trans R S C
  have : Algebra.Smooth L C := Algebra.Smooth.comp L S C
  apply build_neighborhood C y f
  · intro g h
    apply geo
    intro x
    exact (congrArg g (j.commutes x).symm).trans ((h _).trans (j.commutes x))
  · intro g hg x
    let σ : Ω ≃ₐ[S] Ω := AlgEquiv.ofRingEquiv (f := g.val.toRingEquiv) (invariant g)
    have eq : σ b.val = b.val := congrArg Subtype.val (st _ hg)
    change σ (j x) = j x
    obtain ⟨p,n,e⟩ := form x
    rw [e,map_mul,map_pow,map_inv₀,← aeval_algHom_apply,← aeval_algHom_apply,eq]
  · intro g h
    apply sep
    apply Subtype.ext
    rw [act_apply,← er]
    exact h r
  intro U hT hv x
  have q (p : S[X]) : aeval b.val p ∈ U := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hT ⟨_,(Algebra.IsIntegral.isIntegral (R := R) _).map i⟩) (pow_mem (hT b) _)
  change j x ∈ U
  obtain ⟨p,n,e⟩ := form x
  rw [e,← eu]
  exact mul_mem (q _) (pow_mem (hv u uy) _)

attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option synthInstance.maxHeartbeats 40000 in
set_option backward.isDefEq.respectTransparency true in
theorem neighborhood {J k : Type} [Field k] [Finite k] [Finite J]
    (y : LocalSystemEquidistribution.Ab (MvPolynomial J k) →+* AlgebraicClosure k)
    (z : MvPolynomial J k →ₐ[k] AlgebraicClosure k) (e : ∀ x, y (algebraMap (MvPolynomial J k) _ x) = z x)
    (f : G0 (MvPolynomial J k) →* Q) (o : IsOpen (f.ker : Set (G0 (MvPolynomial J k)))) :
    Nonempty (Neighborhood y f) := by
  obtain ⟨i,hi⟩ := polynomial_embedding k J
  have := flat_constants k J
  exact of_polynomials (L := AlgebraicClosure k) (R := MvPolynomial J k) (Q := Q)
    (MvPolynomial J (AlgebraicClosure k)) i hi (fun _ => geometric_of_fixed i)
    (fixed_over i) y (section_of i y z e) f o

end Geometric
end CatLib.Frobenius.Gln
