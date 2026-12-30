/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:27:39 +08:00
-/
import integrations.gln.GeometricPolynomial
import CatLib.FusionCategory.Frobenius.DerivativeUnits

/-! # A separating element with invertible derivative at the point

Pass to a positive power in the separable closure. The indicator
still separates the same cosets. Every other conjugate reduces to
zero, so all differences with the chosen element reduce to units.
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
open Polynomial SpecializationCoordinateChart SpecializationOpenStabilizer
variable {R S L Q : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S]
    [Field L] [Group Q] [Algebra S (FractionFieldClosure R)]
    [IsScalarTower R S (FractionFieldClosure R)] [FaithfulSMul S (FractionFieldClosure R)]
local notation "Ω" => FractionFieldClosure R
local notation "Ints" => LocalSystemEquidistribution.Ab R

def nonvanishing (y : Ints →+* L) : Submonoid Ω where
  carrier := {x | ∃ a : Ints, a.val = x ∧ y a ≠ 0}
  one_mem' := ⟨1,rfl,by rw [map_one]; exact one_ne_zero⟩
  mul_mem' := by
    rintro x z ⟨a,rfl,u⟩ ⟨b,rfl,v⟩
    exact ⟨a*b,rfl,by rw [map_mul]; exact mul_ne_zero u v⟩

private theorem separable_power (K : Type) [Field K] {M : Type} [Field M] [Algebra K M]
    [Algebra.IsAlgebraic K M] (x : M) : ∃ n : ℕ, 0 < n ∧ IsSeparable K (x^n) := by
  let E := separableClosure K M
  obtain ⟨n,a,e⟩ := IsPurelyInseparable.pow_mem E (ringExpChar E) x
  refine ⟨_,pow_pos (expChar_pos E (ringExpChar E)) n,mem_separableClosure_iff.mp ?_⟩
  rw [← e]
  exact a.property

theorem simple_indicator (S : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Algebra R S] [Algebra S (FractionFieldClosure R)]
    [IsScalarTower R S (FractionFieldClosure R)] [FaithfulSMul S (FractionFieldClosure R)]
    (geo : ∀ g : FractionFieldGaloisGroup R,
      (∀ x : S, g (algebraMap S Ω x) = algebraMap S Ω x) → Geo g)
    (y : Ints →+* L) (sec : ∀ c : L, ∃ x : Ints, y x = c ∧ ∀ g : G0 R, act g x = x)
    (f : G0 R →* Q) (o : IsOpen (f.ker : Set (G0 R))) :
    ∃ b : Ints, (∀ g ∈ inertia y, act g b = b) ∧
      (∀ g : G0 R, act g b = b → f g ∈ (inertia y).map f) ∧
      aeval b.val (derivative (minpoly S b.val)) ∈ nonvanishing y := by
  let := FractionRing.liftAlgebra S Ω
  have := FractionRing.isScalarTower_liftAlgebra S Ω
  let F := FractionRing S
  have : IsScalarTower R F Ω := .to₁₃₄ R S F _
  have : Algebra.IsAlgebraic R Ω := isAlgebraic_fractionField_closure
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.extendScalars (R := R)
    (fun x z h => inj (by rw [IsScalarTower.algebraMap_apply R F _,h,
      ← IsScalarTower.algebraMap_apply R F _]))
  obtain ⟨b,val,st,sep⟩ := indicator y sec f o
  obtain ⟨n,hn,s⟩ := separable_power F b.val
  have perm (g : G0 R) (p : y (act g (b^n)) ≠ 0) :
      act g (b^n) = b^n ∧ f g ∈ (inertia y).map f := by
    have e := sep g (fun t => p (by rw [map_pow,map_pow,t,zero_pow hn.ne']))
    exact ⟨by rw [map_pow,e.1],e.2⟩
  have v : y (b^n) = 1 := by rw [map_pow,val,one_pow]
  refine ⟨b^n,fun g hg => by rw [map_pow,st g hg],
    fun g h => (perm g (by rw [h,v]; exact one_ne_zero)).2,?_⟩
  apply Affine.derivative_mem (F := F) _ (IsIntegral.tower_top (R := R) (b^n : Ints).property) s
  intro σ ne
  obtain ⟨g,eq⟩ := up (L := F) (B := R) (fun x =>
    ⟨algebraMap R F x,(IsScalarTower.algebraMap_apply R F Ω x).symm⟩) σ
  let a : G0 R := ⟨g,geo g fun x => (eq _).trans ((σ.restrictScalars S).commutes x)⟩
  have e : (act a (b^n)).val = σ (b^n : Ints).val := eq _
  refine ⟨b^n - act a (b^n),by rw [← e]; rfl,?_⟩
  rw [map_sub,sub_ne_zero,v]
  intro h
  have same := (perm a (by rw [← h]; exact one_ne_zero)).1
  exact ne (e.symm.trans (congrArg Subtype.val same))

end Geometric

open Lean in
run_cmd do
  for name in [``External.Companion.Affine.root_localization, ``External.Companion.adicCocycles.finite_test, ``Geometric.fixed_over,
      ``Geometric.simple_indicator, ``Valuations.point_divisor] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
