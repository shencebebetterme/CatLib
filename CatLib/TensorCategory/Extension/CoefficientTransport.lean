/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:10:35 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TwistedTwo
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! # Equivariant change of multiplicative coefficients

An equivariant group isomorphism `e : A ≃* B` induces additive isomorphisms
`Hⁿ(G,A) ≃+ Hⁿ(G,B)`. On multiplicative two- and three-cocycles these maps
are represented by applying `e` pointwise. We use the functoriality of
Mathlib's inhomogeneous cochain complex in every degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.CoefficientTransport
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
universe u

/-- Change the translation group of a torsor along `e : L ≃+ M`.
The underlying points are unchanged, and their difference is mapped by `e`. -/
@[instance_reducible] def torsor {L M P : Type*} [AddGroup L] [AddGroup M]
    (e : L ≃+ M) (t : AddTorsor L P) : AddTorsor M P := by
  letI := t
  exact {
    nonempty := t.nonempty
    vadd := fun x p => e.symm x +ᵥ p
    vsub := fun p q => e (p -ᵥ q)
    zero_vadd := fun p => by
      change e.symm 0 +ᵥ p = p
      rw [map_zero, zero_vadd]
    add_vadd := fun x y p => by
      change e.symm (x + y) +ᵥ p = e.symm x +ᵥ e.symm y +ᵥ p
      rw [map_add, add_vadd]
    vsub_vadd' := fun p q => by
      change e.symm (e (p -ᵥ q)) +ᵥ q = p
      rw [AddEquiv.symm_apply_apply, vsub_vadd]
    vadd_vsub' := fun x p => by
      change e ((e.symm x +ᵥ p) -ᵥ p) = x
      rw [vadd_vsub, AddEquiv.apply_symm_apply] }

variable {G A B : Type u} [Group G] [CommGroup A] [CommGroup B]
  {σ : G →* MulAut A} {τ : G →* MulAut B}
  (e : A ≃* B) (h : ∀ g x, e (σ g x) = τ g (e x))

/-- An equivariant multiplicative equivalence is an isomorphism of the
integral representations underlying the two coefficient modules. -/
def iso : twistedCoefficients σ ≅ twistedCoefficients τ := by
  let f := MulEquiv.toAdditive e
  let t : Additive A ≃ₗ[ULift.{u} ℤ] Additive B :=
    { f with map_smul' := fun r x => map_zsmul f r.down x }
  refine Rep.mkIso (Representation.Equiv.mk t fun g => ?_)
  ext x
  exact h g x.toMul

/-- The additive change of coefficients in group cohomology. -/
def cohomology (n : ℕ) :
    groupCohomology (twistedCoefficients σ) n ≃+ groupCohomology (twistedCoefficients τ) n :=
  ((groupCohomology.functor _ G n).mapIso (iso e h)).toLinearEquiv.toAddEquiv

include h in
/-- On a cocycle represented by `f`, change of coefficients is pointwise. -/
theorem cohomology_mk {n : ℕ} (f : (Fin n → G) → Additive A)
    (hf : inhomogeneousCochains.d (twistedCoefficients σ) n f = 0)
    (g : (Fin n → G) → Additive B) (hg : inhomogeneousCochains.d (twistedCoefficients τ) n g = 0)
    (eq : ∀ p, e (f p).toMul = (g p).toMul) :
    cohomology e h n (π _ n (cocyclesMk (A := twistedCoefficients σ) f hf)) =
      π _ n (cocyclesMk (A := twistedCoefficients τ) g hg) := by
  let φ := (iso e h).hom
  let z := cocyclesMk (A := twistedCoefficients σ) f hf
  change groupCohomology.map (MonoidHom.id G) φ n (π (twistedCoefficients σ) n z) = _
  rw [π_map_apply]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (twistedCoefficients τ) n)).mp inferInstance
  have a := HomologicalComplex.cyclesMap_i
    (cochainsMap (A := twistedCoefficients σ) (MonoidHom.id G) φ) n
  have t := ConcreteCategory.congr_hom a z
  change iCocycles _ n (cocyclesMap (MonoidHom.id G) φ n z) =
    (cochainsMap (A := twistedCoefficients σ) (MonoidHom.id G) φ).f n (iCocycles _ n z) at t
  rw [t, iCocycles_mk]
  dsimp only [z]
  rw [iCocycles_mk]
  funext p
  exact eq p

include h in
/-- Equivariance carries the twisted two-cocycle equation to the new coefficients. -/
theorem two {j : G → G → A} (hj : IsTwistedTwoCocycle σ j) :
    IsTwistedTwoCocycle τ (fun a b => e (j a b)) := by
  intro a b c
  simpa only [map_mul,h] using congrArg e (hj a b c)

include h in
/-- Equivariance carries the twisted three-cocycle equation to the new coefficients. -/
theorem three {ω : G → G → G → A} (hω : IsTwistedThreeCocycle σ ω) :
    IsTwistedThreeCocycle τ (fun a b c => e (ω a b c)) := by
  intro a b c d
  simpa only [map_mul,h] using congrArg e (hω a b c d)

/-- The coordinate of a comparison ratio transforms by `[j] ↦ [e ∘ j]`. -/
theorem cohomology_two {j : G → G → A} (hj : IsTwistedTwoCocycle σ j) :
    cohomology e h 2 hj.cohomologyClass = (two e h hj).cohomologyClass :=
  cohomology_mk e h _ _ _ _ (fun _ => rfl)

/-- The coordinate of an associativity defect transforms by `[ω] ↦ [e ∘ ω]`. -/
theorem cohomology_three {ω : G → G → G → A} (hω : IsTwistedThreeCocycle σ ω) :
    cohomology e h 3 hω.cohomologyClass = (three e h hω).cohomologyClass :=
  cohomology_mk e h _ _ _ _ (fun _ => rfl)

end CatLib.CoefficientTransport
