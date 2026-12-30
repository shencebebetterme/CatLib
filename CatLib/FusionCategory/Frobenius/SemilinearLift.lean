/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:49:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineDegree

/-! # Lifting a base automorphism to the normalization

Extend the action first to the fraction field and then to a separable
closure. For Frobenius on coefficients we can prescribe its action on
the entire algebraic closure of the constants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open NormalExtension
variable {R K L E : Type} [CommRing R] [Field K] [Field L] [Field E]

theorem extend_separable [Algebra K L] [Algebra.IsSeparable K L] [IsSepClosed E]
    (i : K →+* E) : ∃ f : L →+* E, ∀ a, f (algebraMap K L a) = i a := by
  let := i.toAlgebra
  exact ⟨IsSepClosed.lift.toRingHom,IsSepClosed.lift.commutes⟩

theorem extend_normalization [IsDomain R] (u : R ≃+* R) :
    ∃ f : LiftRing R →+* LiftRing R, Function.Injective f ∧
      ∀ a, f (algebraMap R _ a) = algebraMap R _ (u a) := by
  let i : FractionRing R ≃+* FractionRing R := IsFractionRing.ringEquivOfRingEquiv u
  let j := (algebraMap (FractionRing R) (Sep R)).comp i.toRingHom
  obtain ⟨h,act⟩ := extend_separable (L := Sep R) j
  have eq : (algebraMap R (Sep R)).comp u.toRingHom = h.comp (algebraMap R _) := by
    apply RingHom.ext
    intro a
    change algebraMap R _ (u a) = h (algebraMap R _ a)
    rw [IsScalarTower.algebraMap_apply R (FractionRing R) (Sep R),
      IsScalarTower.algebraMap_apply R (FractionRing R) (Sep R),act]
    exact congrArg (algebraMap _ _) (IsFractionRing.ringEquivOfRingEquiv_algebraMap u a).symm
  let g := h.comp (integralClosure R (Sep R)).val.toRingHom
  let f := g.codRestrict (integralClosure R (Sep R)) (fun a =>
    IsIntegral.map_of_comp_eq u.toRingHom h eq a.property)
  exact ⟨f,fun _ _ e => Subtype.ext (h.injective (congrArg Subtype.val e)),
    fun a => Subtype.ext (DFunLike.congr_fun eq a).symm⟩

variable {k : Type} [Field k] [Finite k] {P : NormalExtension R}

theorem NormalExtension.Constants.conjugate (C : Constants P k)
    (v : AlgebraicClosure k →+* P.S)
    (eq : ∀ a : k, v (algebraMap k _ a) = C.i (algebraMap k _ a)) (point : R →+* k) :
    ∃ g : P.G, ∀ a, v a = g • C.i a := by
  let j := algebraMap P.S (FractionRing P.S)
  obtain ⟨z,h⟩ := conjugate_lifts (G := Absolute k)
    (fun x => generic_locally_constant (K := k) x) (j.comp v) (j.comp C.i) (by
      intro a ha
      obtain ⟨b,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) a).mpr ha
      rw [RingHom.comp_apply,RingHom.comp_apply,eq])
  obtain ⟨d,rfl⟩ := (profinitePower k).surjective z
  obtain ⟨g,rfl⟩ := C.surjective point d
  exact ⟨g,fun a => (IsFractionRing.injective P.S _ (h a)).symm.trans (C.acts _ _)⟩

theorem constants_base [IsDomain R] [IsIntegrallyClosed R] (i : k →+* R) (a : k) :
    (constants i).i (algebraMap k _ a) = algebraMap R _ (i a) := by
  let := i.toAlgebra
  let := ((algebraMap R (Sep R)).comp i).toAlgebra
  let j : AlgebraicClosure k →ₐ[k] Sep R := IsSepClosed.lift
  exact Subtype.ext (j.commutes a)

variable [IsDomain R] [IsIntegrallyClosed R]

/-- Adjust a lift by a deck transformation to prescribe its effect on
the algebraic closure of the constants. -/
theorem lift_with_constants (i : k →+* R) (point : R →+* k)
    (u : R ≃+* R) (v : k ≃+* k) (τ : AlgebraicClosure k ≃+* AlgebraicClosure k)
    (uv : ∀ a, u (i a) = i (v a)) (tv : ∀ a, τ (algebraMap k _ a) = algebraMap k _ (v a)) :
    ∃ f : (generic R).S →+* (generic R).S, Function.Injective f ∧
      (∀ a, f (algebraMap R _ a) = algebraMap R _ (u a)) ∧
      ∀ b, f ((constants i).i b) = (constants i).i (τ b) := by
  let S := generic R
  obtain ⟨f,hf,base⟩ := (show ∃ f : S.S →+* S.S, Function.Injective f ∧
    ∀ a, f (algebraMap R _ a) = algebraMap R _ (u a) from extend_normalization u)
  let C := constants i
  let j := f.comp (C.i.comp τ.symm.toRingHom)
  have e (a : k) : j (algebraMap k _ a) = C.i (algebraMap k _ a) := by
    obtain ⟨b,rfl⟩ := v.surjective a
    change f (C.i (τ.symm (algebraMap k _ (v b)))) = _
    rw [← tv,τ.symm_apply_apply,tv,constants_base,base,uv,constants_base]
  obtain ⟨g,eq⟩ := C.conjugate j e point
  let w := MulSemiringAction.toRingHom S.G S.S g⁻¹
  refine ⟨w.comp f,fun _ _ h => hf (MulAction.injective g⁻¹ h),fun a => ?_,fun b => ?_⟩
  · exact (congrArg w (base a)).trans (S.base _ _)
  have h : f (C.i b) = g • C.i (τ b) := by
    rw [← eq]
    change f (C.i b) = f (C.i (τ.symm (τ b)))
    rw [τ.symm_apply_apply]
  exact (congrArg w h).trans (inv_smul_smul _ _)

end CatLib.Frobenius.External.Companion.Affine
