/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:33:59 +08:00
-/
import integrations.gln.PointWeights

/-! # Point tests and the separable closure

Restriction to the separable closure is a continuous bijection of
absolute Galois groups. The corresponding point tests agree. This
includes the stabilizers at degree zero and every positive power
of arithmetic Frobenius at a closed point.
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
open External.Companion.Affine Affine.NormalExtension Valuations SpecializationOpenStabilizer
variable {R k : Type} [CommRing R] [IsDomain R] [Field k] [Algebra k R]
    {t : ℕ} [Fact t.Prime]
local notation "Ω" => FractionFieldClosure R
local notation "Ints" => LocalSystemEquidistribution.Ab R
local notation "Gₐ" => FractionFieldGaloisGroup R

def restrictDeck (R : Type) [CommRing R] [IsDomain R] :
    FractionFieldGaloisGroup R →* Deck R :=
  AlgEquiv.restrictNormalHom (Sep R)

theorem restrict_cont : Continuous (restrictDeck R) :=
  InfiniteGalois.restrictNormalHom_continuous (separableClosure (FractionRing R) Ω)

theorem restrict_surj : Function.Surjective (restrictDeck R) :=
  AlgEquiv.restrictNormalHom_surjective Ω

theorem restrict_inj : Function.Injective (restrictDeck R) := by
  intro g h e
  ext x
  let p := ringExpChar Ω
  have : ExpChar (Sep R) p :=
    (algebraMap (Sep R) Ω).expChar (algebraMap (Sep R) Ω).injective p
  obtain ⟨n,b,hb⟩ := IsPurelyInseparable.pow_mem (Sep R) p x
  apply (iterateFrobenius Ω p n).injective
  change g x ^ p ^ n = h x ^ p ^ n
  rw [← map_pow,← map_pow,← hb,← AlgEquiv.restrictNormal_commutes,
    ← AlgEquiv.restrictNormal_commutes]
  exact congrArg (algebraMap (Sep R) Ω) (DFunLike.congr_fun e b)

local instance sepTower : IsScalarTower R (Sep R) Ω := .to₁₃₄ R (FractionRing R) (Sep R) _

def embed (R : Type) [CommRing R] [IsDomain R] :
    LiftRing R →ₐ[R] LocalSystemEquidistribution.Ab R :=
  let j := (IsScalarTower.toAlgHom R (Sep R) (FractionFieldClosure R)).comp (LiftRing R).val
  j.codRestrict (LocalSystemEquidistribution.Ab R) fun x => (Algebra.IsIntegral.isIntegral
    (R := R) x).map j

theorem embed_inj : Function.Injective (embed R) := by
  intro x y h
  exact Subtype.ext ((algebraMap (Sep R) Ω).injective (congrArg (fun a : Ints => a.val) h))

theorem embed_action (g : Gₐ) (x : LiftRing R) :
    (embed R (restrictDeck R g • x)).val = g (embed R x) :=
  g.restrictNormal_commutes (Sep R) x.val

theorem power_in_image (t : ℕ) [Fact t.Prime] [CharP R t] (x : Ints) :
    ∃ (n : ℕ) (a : LiftRing R), embed R a = x ^ t ^ n := by
  have : CharP (Sep R) t := charP_of_injective_algebraMap
    (show Function.Injective (algebraMap R (Sep R)) from fun _ _ h =>
      inj (by rw [IsScalarTower.algebraMap_apply R (Sep R) _,h,
        ← IsScalarTower.algebraMap_apply R (Sep R) _])) t
  obtain ⟨n,b,e⟩ := IsPurelyInseparable.pow_mem (Sep R) t x.val
  let i := IsScalarTower.toAlgHom R (Sep R) Ω
  have m : IsIntegral R b := (isIntegral_algHom_iff i (algebraMap (Sep R) Ω).injective).mp
    (by change IsIntegral R (algebraMap (Sep R) Ω b); rw [e]; exact x.property.pow _)
  exact ⟨n,⟨b,m⟩,Subtype.ext e⟩

variable [Algebra.FiniteType k R] {g : FractionFieldGaloisGroup R} {d : R} {n : ℕ}

/-- The separable normalization and the full integral closure
give the same test, even with arbitrary target fields. -/
theorem at_iff (t : ℕ) [Fact t.Prime] [CharP k t] :
    At k d n g ↔ ∃ (F : Type) (_ : Field F) (y : LiftRing R →+* F),
      y (algebraMap R _ d) ≠ 0 ∧
      ∀ x, y (restrictDeck R g • x) = (y x)^(Nat.card k^n) := by
  constructor
  · rintro ⟨x,m,φ,e,h⟩
    refine ⟨_,inferInstance,φ.comp (embed R).toRingHom,?_,fun a =>
      h (embed R a) (embed R (restrictDeck R g • a)) (embed_action _ _).symm⟩
    change φ (embed R (algebraMap R _ d)) ≠ 0
    rwa [(embed R).commutes,e]
  rintro ⟨F,_,y,m,fr⟩
  have : CharP R t := charP_of_injective_algebraMap (algebraMap k R).injective t
  let := (embed R).toRingHom.toAlgebra
  have : IsScalarTower R (LiftRing R) Ints :=
    .of_algebraMap_eq fun r => ((embed R).commutes r).symm
  have : Algebra.IsIntegral (LiftRing R) Ints :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := R) x).tower_top⟩
  obtain ⟨φ,above⟩ := extend_to_integral
    (show Function.Injective (algebraMap (LiftRing R) Ints) from embed_inj)
    ((algebraMap F (AlgebraicClosure F)).comp y)
  have nz : algebraMap R Ints d ∉ RingHom.ker φ := by
    rw [RingHom.mem_ker,IsScalarTower.algebraMap_apply R (LiftRing R) _,above,
      RingHom.comp_apply]
    exact (map_ne_zero_iff _ (algebraMap F _).injective).mpr m
  have := RingHom.ker_isPrime φ
  obtain ⟨z,ψ,mz,e,h⟩ := SpecializationCoordinateChart.pt (ka := k)
    (kb := AlgebraicClosure k) (RingHom.ker φ) d nz
  have eq (x : LiftRing R) : ψ (embed R (restrictDeck R g • x)) =
      ψ (embed R x)^(Nat.card k ^ n) := by
    rw [← map_pow,← sub_eq_zero,← map_sub]
    apply h
    rw [RingHom.mem_ker,map_sub,map_pow]
    change φ (algebraMap (LiftRing R) Ints _) - φ (algebraMap (LiftRing R) Ints _) ^ _ = 0
    rw [above,above,RingHom.comp_apply,RingHom.comp_apply,fr,map_pow,sub_self]
  refine ⟨z,mz,ψ,e,fun a b h => ?_⟩
  obtain ⟨r,x,hx⟩ := power_in_image t a
  have eb : embed R (restrictDeck R g • x) = b^t^r := by
    apply Subtype.ext
    rw [embed_action,hx]
    change g (a.val ^ t ^ r) = b.val ^ t ^ r
    rw [map_pow,h]
  have q := eq x
  rw [eb,hx,map_pow,map_pow,← pow_mul,mul_comm,pow_mul] at q
  have : CharP (AlgebraicClosure k) t :=
    charP_of_injective_algebraMap (algebraMap k _).injective t
  exact (iterateFrobenius (AlgebraicClosure k) t r).injective q

theorem inertia_iff [IsIntegrallyClosed R] (t : ℕ) [Fact t.Prime] [CharP k t] :
    At k d 0 g ↔ restrictDeck R g ∈ (generic R).inertia d := by
  rw [at_iff t]
  simp only [pow_zero,pow_one]
  rfl

variable [Finite k]

omit [Algebra k R] [Algebra.FiniteType k R] in
theorem degree_action [IsIntegrallyClosed R] (C : Constants (generic R) k)
    (g : FractionFieldGaloisGroup R) (n : ℕ) :
    C.degree (restrictDeck R g) = External.Companion.frobenius^n ↔ Deg k g n := by
  let j : AlgebraicClosure k →+* Ω :=
    (LocalSystemEquidistribution.Ab R).val.toRingHom.comp ((embed R).toRingHom.comp C.i)
  have eq (x : AlgebraicClosure k) :
      j (profinitePower k (C.degree (restrictDeck R g)) x) = g (j x) := by
    exact (congrArg (fun b : LiftRing R => (embed R b).val) (C.acts (restrictDeck R g) x)).trans
      (embed_action g (C.i x))
  let := j.toAlgebra
  constructor
  · intro m x hx
    obtain ⟨l,hl,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    have int : IsIntegral (AlgebraicClosure k) x := IsIntegral.of_pow hl (e ▸ isIntegral_one)
    obtain ⟨z,rfl⟩ := int.mem_range_algebraMap_of_minpoly_splits (K := AlgebraicClosure k)
      (IsAlgClosed.splits _)
    change g (j z) = j z ^ _
    rw [← eq,m,profinitePower_at,map_pow]
  intro h
  apply (profinitePower k).injective
  apply AlgEquiv.ext
  intro x
  by_cases nz : x = 0
  · simp [nz]
  apply j.injective
  rw [eq,profinitePower_at,map_pow]
  apply h
  let E := IntermediateField.adjoin k ({x} : Set (AlgebraicClosure k))
  have : FiniteDimensional k E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := k) x)
  have : Finite E := Module.finite_of_finite k
  let z : E := IntermediateField.AdjoinSimple.gen k x
  have z0 : z ≠ 0 := fun e => nz (congrArg Subtype.val e)
  exact (j.comp (algebraMap E _)).toMonoidHom.isOfFinOrder
    ((Units.coeHom _).isOfFinOrder (isOfFinOrder_of_finite (Units.mk0 z z0)))

end Geometric
end CatLib.Frobenius.Gln
