/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The endomorphisms of the identity of the unit are the functions on its simple summands.
-/
public import CatLib.TwoCategory.Classification.Families
public import CatLib.TwoCategory.Classification.Multifusion.EndUnit
public import CatLib.TensorCategory.Grothendieck.BasedRing

@[expose] public section
open CatLib
/-!
# Functions on the simple summands of the unit

A finite reduced algebra over an algebraically closed field is the algebra of functions on its
characters.  So the endomorphisms of the identity of the unit of a multifusion 2-category are the
functions on the simple summands of the unit.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.bijective_algHom_apply`: finite reduced algebras.
* `CatLib.HigherCategory.MultifusionClassification.SuperMultifusion.bijective_toFun`: multifusion
  2-categories.
-/

universe w u

open CategoryTheory MonoidalCategory CatLib.TwoCategory CatLib.TensorCategory

namespace CatLib.HigherCategory.MultifusionClassification

/-- Finitely many linearly independent linear forms take arbitrary values together. -/
theorem surjective_of_linearIndependent {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Finite ι] {f : ι → V →ₗ[k] k} (hf : LinearIndependent k f) :
    Function.Surjective fun (v : V) (i : ι) => f i v := by
  classical
  cases nonempty_fintype ι
  refine (LinearMap.dualMap_injective_iff (f := LinearMap.pi f)).1
    ((injective_iff_map_eq_zero _).2 fun φ hφ => ?_)
  have h : ∑ i, φ (fun j => if i = j then 1 else 0) • f i = 0 := by
    ext v
    have h1 := LinearMap.congr_fun hφ v
    rw [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ] at h1
    simpa [mul_comm] using h1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [Fintype.linearIndependent_iff.1 hf _ h]

/-- **A finite reduced algebra over an algebraically closed field** is the algebra of functions on
its characters. -/
theorem bijective_algHom_apply (k R : Type*) [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [Module.Finite k R] [IsReduced R] : Function.Bijective fun (a : R) (χ : R →ₐ[k] k) => χ a := by
  refine ⟨fun a b h => ?_, surjective_of_linearIndependent
    (linearIndependent_algHom_toLinearMap' k R k)⟩
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  by_contra hab
  obtain ⟨m, hm, hm'⟩ : ∃ m : Ideal R, m.IsPrime ∧ a - b ∉ m := by
    by_contra! h1
    exact hab (sub_eq_zero.1 ((mem_nilradical.1 (by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun {I} hI => h1 I hI)).eq_zero))
  have := IsArtinianRing.isMaximal_of_isPrime m
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hb : Function.Bijective (algebraMap k (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let c : R →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k _) hb).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ k m)
  exact hm' (Ideal.Quotient.eq.1 ((AlgEquiv.ofBijective (Algebra.ofId k _) hb).symm.injective
    (congrFun h c)))

/-- The endomorphisms of the unit of a multifusion category are the functions on their
characters. -/
theorem bijective_unit_algHom (k : Type w) {D : Type u} [Field k] [IsAlgClosed k] [Category.{w} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [AdmitsMultifusion k D] :
    Function.Bijective fun (a : End (𝟙_ D)) (χ : End (𝟙_ D) →ₐ[k] k) => χ a := by
  let _ : CommRing (End (𝟙_ D)) :=
    { (inferInstance : Ring (End (𝟙_ D))) with mul_comm := fun f g => End.ext (unit_end_comm g.asHom f.asHom) }
  have : Module.Finite k (𝟙_ D ⟶ 𝟙_ D) := AdmitsLocallyFinite.finite_hom _ _
  have : Module.Finite k (End (𝟙_ D)) := Module.Finite.equiv (End.linearEquiv (R := k) (X := 𝟙_ D)).symm
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have : IsReduced (End (𝟙_ D)) := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha => by
    obtain ⟨b, hb⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k a.asHom
    have h1 : a.asHom ≫ a.asHom = 0 := congrArg End.asHom ((pow_two a).symm.trans ha)
    apply End.ext
    rw [← hb, unit_end_comm b a.asHom, reassoc_of% h1, Limits.zero_comp]
    rfl
  exact bijective_algHom_apply k (End (𝟙_ D))

/-- **The endomorphisms of the identity of the unit** are the functions on its simple summands. -/
theorem SuperMultifusion.bijective_toFun {k : Type u} [Field k] [IsAlgClosed k]
    (X : SuperMultifusion k) : Function.Bijective fun (a : X.Unit) (χ : X.Point) => χ.toFun a := by
  have := isMultifusion_endUnit X.isMultifusion
  have h := bijective_unit_algHom k (D := X.toCentralCat.toGrayCat.EndUnit 0)
  let l := End.linearEquiv (R := k) (X := 𝟙_ (X.toCentralCat.toGrayCat.EndUnit 0))
  let e : X.Point ≃ (End (𝟙_ (X.toCentralCat.toGrayCat.EndUnit 0)) →ₐ[k] k) :=
    { toFun := fun χ => AlgHom.ofLinearMap (χ.toFun.comp l.toLinearMap) χ.map_one fun a b =>
        (χ.map_mul b.asHom a.asHom).trans (mul_comm _ _)
      invFun := fun χ => ⟨χ.toLinearMap.comp l.symm.toLinearMap, fun a b => (map_mul χ (End.of b) (End.of a)).trans (mul_comm _ _), map_one χ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.arrowCongr (Equiv.refl k)).symm.bijective.comp (h.comp l.symm.bijective)

end CatLib.HigherCategory.MultifusionClassification
