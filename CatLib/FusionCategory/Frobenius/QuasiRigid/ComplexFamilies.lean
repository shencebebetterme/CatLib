/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:31:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.GeneratorCoordinates
public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialDetection
public import CatLib.FusionCategory.Frobenius.CharacterFamily
public import CatLib.FusionCategory.Frobenius.AlgebraicCharacter
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # A generic complex point of a family of representations

The coefficient domain of a countable family can be embedded into ℂ.
Any trace algebraic at such an embedding is constant on that family.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000

set_option synthInstance.maxHeartbeats 100000
open Cardinal
open scoped Cardinal

namespace GenericPoint

variable {J : Type} {A : Subalgebra ℂ (J → ℂ)} [IsDomain A]

def specialize (A : Subalgebra ℂ (J → ℂ)) (j : J) : A →+* ℂ :=
  (Pi.evalRingHom (fun _ : J => ℂ) j).comp A.val.toRingHom

omit [IsDomain A] in
theorem attains {I Ω : Type} (x : I → A) {f : A →+* ℂ} (u : Injective f)
    (z : Ω → I → ℂ) (y : Ω) (t : J → Ω)
    (e : z y = f ∘ x) (d : ∀ j, z (t j) = specialize A j ∘ x)
    {P : Ω → Prop} (h : ∀ᶠ w in around z y, P w) : ∃ j, P (t j) := by
  obtain ⟨p,q,r⟩ := near_iff.mp (Filter.eventually_comap.mp h)
  rw [e,← map_at,ne_eq,map_eq_zero_iff _ u] at q
  obtain ⟨j,a⟩ : ∃ j, specialize A j (atPoint x p) ≠ 0 := by
    by_contra! b
    exact q (Subtype.ext (funext b))
  refine ⟨j,r _ ?_ ?_ (t j) rfl⟩
  · intro v hv
    rw [e,← map_at,map_eq_zero_iff _ u] at hv
    rw [d,← map_at,hv,map_zero]
  · rwa [d,← map_at]

/-- A faithful evaluation. This is a ring map and may move complex
constants. It preserves the equations over ℤ defining the tests. -/
theorem embedding [Countable J] [Infinite J] (A : Subalgebra ℂ (J → ℂ)) [IsDomain A] :
    ∃ f : A →+* ℂ, Injective f := by
  have : CharZero A := (specialize A (Classical.arbitrary J)).charZero
  let K := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have h : #K ≤ #ℂ := by
    rw [show #K = #A from mk_fractionRing A]
    apply (mk_subtype_le (fun x : J → ℂ => x ∈ A)).trans
    rw [mk_arrow,lift_id,lift_id,mk_complex,mk_eq_aleph0 J,continuum_power_aleph0]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  obtain ⟨f⟩ := CatLib.exists_complex_ringHom_of_embedding K e
  exact ⟨f.comp (algebraMap A K),f.injective.comp (IsFractionRing.injective A K)⟩

/-- Algebraicity at a faithful evaluation forces constancy on the
entire family, since ℂ is algebraically closed. -/
theorem constant {f : A →+* ℂ} (u : Injective f) {a : A}
    (alg : IsAlgebraic ℚ (f a)) : ∃ c : ℂ, ∀ j, a.val j = c := by
  let F := FractionRing A
  let i := algebraMap A F
  have : CharZero A := f.charZero
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let : Algebra ℚ A := ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)).toAlgebra
  have b := (isAlgebraic_algHom_iff f.toRatAlgHom u (a := a)).mp alg
  have x : IsAlgebraic ℂ (i a) :=
    (b.algHom i.toRatAlgHom).extendScalars (algebraMap ℚ ℂ).injective
  have := IntermediateField.adjoin.finiteDimensional x.isIntegral
  have : Algebra.IsAlgebraic ℂ (IntermediateField.adjoin ℂ ({i a} : Set F)) :=
    ⟨fun _ => IsAlgebraic.of_finite _ _⟩
  have hm : i a ∈ IntermediateField.adjoin ℂ ({i a} : Set F) :=
    IntermediateField.mem_adjoin_simple_self _ _
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin ℂ ({i a} : Set F))] at hm
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hm
  have h : algebraMap ℂ A c = a := IsFractionRing.injective A F
    ((IsScalarTower.algebraMap_apply ℂ A F c).symm.trans hc)
  exact ⟨c,fun j => congrArg (fun y : A => y.val j) h.symm⟩

end GenericPoint

end CatLib.Frobenius.Deformation
