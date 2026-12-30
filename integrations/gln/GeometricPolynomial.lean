/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:23:00 +08:00
-/
import integrations.gln.GeometricPoint
import AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.TensorProductLift

/-! # The chart over the algebraic closure of its constants

Use the pushout for polynomial rings to supply flatness.
The Galois group over the larger polynomial ring acts as
the geometric subgroup over the original one.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 22000
namespace Geometric
open SpecializationOpenStabilizer

variable {k J : Type} [Field k] [Finite k]
attribute [local instance] MvPolynomial.algebraMvPolynomial
omit [Finite k] in
theorem flat_constants (k J : Type) [Field k] :
    Module.Flat (MvPolynomial J k) (MvPolynomial J (AlgebraicClosure k)) :=
  Module.Flat.isBaseChange k _ (AlgebraicClosure k) _ Algebra.IsPushout.out

local notation "Poly₀" => MvPolynomial J k
local notation "Polybar" => MvPolynomial J (AlgebraicClosure k)
local notation "kbar" => AlgebraicClosure k
local notation "Ω" => FractionFieldClosure Poly₀
local notation "Ints" => LocalSystemEquidistribution.Ab Poly₀

omit [Finite k] in
theorem polynomial_embedding (k J : Type) [Field k] :
    ∃ i : (MvPolynomial J (AlgebraicClosure k)) →ₐ[MvPolynomial J k]
        (FractionFieldClosure (MvPolynomial J k)), Function.Injective i := by
  let R := MvPolynomial J k
  let S := MvPolynomial J (AlgebraicClosure k)
  have : Module.Flat R S := flat_constants k J
  have : Module.IsTorsionFree R (FractionFieldClosure R) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  let f : S →ₐ[R] FractionFieldClosure R := IsAlgClosed.lift
  refine ⟨f,?_⟩
  apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R := R)
  apply (Submodule.eq_bot_iff _).mpr
  intro r hr
  change f (algebraMap R S r) = 0 at hr
  rw [f.commutes] at hr
  exact (map_eq_zero_iff _ inj).mp hr

variable (i : MvPolynomial J (AlgebraicClosure k) →ₐ[MvPolynomial J k]
    FractionFieldClosure (MvPolynomial J k))

def constantsIn : kbar →+* Ints :=
  let j := i.toRingHom.comp (algebraMap kbar Polybar)
  j.codRestrict Ints fun x => (Algebra.IsIntegral.isIntegral (R := Poly₀)
    (algebraMap kbar Polybar x)).map i

theorem fixed_constants (g : G0 Poly₀) (c : kbar) :
    act g (constantsIn i c) = constantsIn i c :=
  Subtype.ext (RigD.geo_fix (ka := k) (i.toRingHom.comp (algebraMap kbar Polybar))
    g.property c)

include i in
theorem section_of (y : Ints →+* kbar) (z : Poly₀ →ₐ[k] kbar)
    (e : ∀ x, y (algebraMap Poly₀ _ x) = z x) :
    ∀ c : kbar, ∃ x : Ints, y x = c ∧ ∀ g : G0 Poly₀, act g x = x := by
  let j : kbar →ₐ[k] kbar :=
    ⟨y.comp (constantsIn i),fun c => by
      have h : constantsIn i (algebraMap k kbar c) =
          algebraMap Poly₀ Ints (algebraMap k Poly₀ c) := by
        apply Subtype.ext
        change i (algebraMap kbar Polybar (algebraMap k kbar c)) =
          algebraMap Poly₀ Ω (algebraMap k Poly₀ c)
        rw [← i.commutes]
        simp only [MvPolynomial.algebraMap_eq,MvPolynomial.algebraMap_def,MvPolynomial.map_C]
      change y (constantsIn i (algebraMap k kbar c)) = _
      rw [h,e,z.commutes]⟩
  intro c
  obtain ⟨a,ha⟩ := (AlgHom.normal_bijective k kbar kbar j).2 c
  exact ⟨_,ha,fun g => fixed_constants i g a⟩

theorem fixed_over (g : G0 Poly₀) (x : Polybar) : g.val (i x) = i x := by
  let j := (g.val.toRingEquiv.toRingHom).comp i.toRingHom
  suffices j = i.toRingHom from DFunLike.congr_fun this x
  apply MvPolynomial.ringHom_ext
  · intro c
    exact congrArg Subtype.val (fixed_constants i g c)
  intro n
  have t : i (MvPolynomial.X n) =
      algebraMap Poly₀ Ω (MvPolynomial.X n) := by
    rw [← i.commutes,MvPolynomial.algebraMap_def,MvPolynomial.map_X]
  exact (congrArg g.val t).trans ((g.val.restrictScalars Poly₀).commutes _ |>.trans t.symm)

omit [Finite k] in
theorem geometric_of_fixed {g : FractionFieldGaloisGroup Poly₀}
    (h : ∀ x : Polybar, g (i x) = i x) : Geo g := by
  let j := i.toRingHom.comp (algebraMap kbar Polybar)
  let := j.toAlgebra
  intro x hx
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have ix : IsIntegral kbar x := IsIntegral.of_pow hn (e ▸ isIntegral_one)
  obtain ⟨a,rfl⟩ := ix.mem_range_algebraMap_of_minpoly_splits (K := kbar) (IsAlgClosed.splits _)
  exact h (algebraMap kbar Polybar a)

end Geometric
end CatLib.Frobenius.Gln
