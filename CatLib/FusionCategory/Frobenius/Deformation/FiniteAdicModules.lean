/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:18:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.CoefficientDigits

/-! # Finite generation from a finite reduction
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

open Submodule

theorem mod_map {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) {x y : M} {I : Ideal A}
    (h : SModEq (I • (⊤ : Submodule A M)) x y) :
    SModEq (I • (⊤ : Submodule A N)) (f x) (f y) := by
  refine (h.map f).mono ?_
  rw [Submodule.map_smul'']
  gcongr
  exact le_top

theorem precomplete_pi (I : Ideal A) [IsPrecomplete I A] (ι : Type*) [Fintype ι] :
    IsPrecomplete I (ι → A) := by
  apply isPrecomplete_iff.mpr
  intro f h
  have t (i : ι) := IsPrecomplete.prec (I := I) (f := fun n => f n i)
    (inferInstance : IsPrecomplete I A) (fun e => mod_map (LinearMap.proj i) (h e))
  choose g v using t
  refine ⟨g,fun n => ?_⟩
  have a (i : ι) (_ : i ∈ Finset.univ) := mod_map
    (LinearMap.single (R := A) (φ := fun _ : ι => A) i) (v i n)
  have k := SModEq.sum a
  simpa only [LinearMap.single_apply,LinearMap.sum_single_apply] using k

theorem finite_of_finite_reduction (I : Ideal A) [IsPrecomplete I A]
    [IsHausdorff I B] [Finite (B ⧸ I.map (algebraMap A B))] : Module.Finite A B := by
  let J : Submodule A B := I • (⊤ : Submodule A B)
  have : Finite (B ⧸ J) := by
    unfold J
    rw [Ideal.smul_top_eq_map]
    exact inferInstanceAs (Finite (B ⧸ I.map (algebraMap A B)))
  let := Fintype.ofFinite (B ⧸ J)
  have := precomplete_pi I (B ⧸ J)
  choose u t using Submodule.Quotient.mk_surjective J
  apply Module.Finite.of_surjective (Fintype.linearCombination A u)
  apply surjective_of_mkQ_comp_surjective (I := I)
  intro z
  refine ⟨Pi.single z 1,?_⟩
  simpa [Fintype.linearCombination_apply,Pi.single_apply,Submodule.mkQ_apply] using t z


open IsLocalRing

theorem Curve.finite [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)]
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] B]
    (h : Curve B) (e : (ℓ : B) ∈ maximalIdeal B) (ne : (ℓ : B) ≠ 0) :
    Module.Finite ℤ_[ℓ] B := by
  let J := maximalIdeal ℤ_[ℓ]
  have eq : J.map (algebraMap ℤ_[ℓ] B) = Ideal.span {(ℓ : B)} := by
    simp [J,PadicInt.maximalIdeal_eq_span_p,Ideal.map_span]
  have : IsHausdorff J B := by
    apply (IsHausdorff.map_algebraMap_iff (S := B) (I := J)).mp
    rw [eq]
    exact IsHausdorff.of_isLocalRing _ _ (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal B).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr e))
  obtain ⟨n,m⟩ := h _ ne
  have : Finite (B ⧸ J.map (algebraMap ℤ_[ℓ] B)) := quotient_finite (eq.symm ▸ m)
  exact finite_of_finite_reduction J
end CatLib.Frobenius.Deformation
