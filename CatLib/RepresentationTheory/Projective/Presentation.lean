/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:25:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveHomQuotient

/-! # Presenting a projective representation by a projective Hom space

Suppose `End(U)` has a basis `t` satisfying the twisted multiplication
rule in diagrammatic order. The orbit of each vector of a projective
representation then gives a linear map out of `Hom(U,U)`. Taking the
sum over a basis gives an equivariant surjection out of `Hom(U,B)` for a
finite sum `B` of copies of `U`. Its kernel can be imposed in the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveHom

open CategoryTheory Limits Preadditive
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k H M : Type*} [Field k] [Group H] [Category* M] [Abelian M] [Linear k M]
    {U : M} (ψ : H → H → kˣ) (t : Module.Basis H k (U ⟶ U))
    (one : t 1 = 𝟙 U) (mul : ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h))
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : H → Module.End k V) (unit : ρ 1 = 1)
    (prod : ∀ g h, ρ g * ρ h = (ψ g h : k) • ρ (g * h))

include one mul unit prod in
/-- A free equivariant cover with one copy of the generator for each basis vector. -/
theorem exists_cover :
    ∃ (B : M) (L : (U ⟶ B) →ₗ[k] V), Function.Surjective L ∧
      ∀ (g : H) (f : U ⟶ B), L (t g ≫ f) = ρ g (L f) := by
  classical
  let b := Module.finBasis k V
  let n := Module.finrank k V
  let W (_ : Fin n) := U
  let p := fun i : Fin n => t.constr k (fun h => ρ h (b i))
  have intertwine (i : Fin n) (g : H) (a : U ⟶ U) : p i (t g ≫ a) = ρ g (p i a) := by
    have h : (p i).comp (Linear.leftComp k U (t g)) = (ρ g).comp (p i) := by
      apply t.ext
      intro r
      simp only [LinearMap.comp_apply, Linear.leftComp_apply, mul, map_smul, p,
        Module.Basis.constr_basis]
      exact (DFunLike.congr_fun (prod g r) (b i)).symm
    exact DFunLike.congr_fun h a
  let L := ∑ i, (p i).comp (Linear.rightComp k U (biproduct.π W i))
  refine ⟨⨁ W, L, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨biproduct.ι W i, ?_⟩
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply]
    rw [Finset.sum_eq_single i]
    · rw [biproduct.ι_π_self, ← one]
      simp [p, unit]
    · intro j _ h
      rw [biproduct.ι_π_ne _ (Ne.symm h), map_zero]
    · simp
  · intro g f
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply,
      Category.assoc, intertwine, map_sum]

include one mul unit prod in
/-- Every finite-dimensional projective action with multiplier `ψ` is realized
on a Hom space, without a semisimplicity or characteristic hypothesis. -/
theorem realize_action [Projective U] [∀ X : M, FiniteDimensional k (U ⟶ X)] :
    ∃ (X : M) (i : (U ⟶ X) ≃ₗ[k] V), ∀ (g : H) (f : U ⟶ X), i (t g ≫ f) = ρ g (i f) := by
  obtain ⟨B, L, surj, equiv⟩ := exists_cover ψ t one mul ρ unit prod
  have stable (a : U ⟶ U) (f : U ⟶ B) (hf : L f = 0) : L (a ≫ f) = 0 := by
    have h : L.comp (Linear.rightComp k U f) = 0 := by
      apply t.ext
      intro g
      change L (t g ≫ f) = 0
      rw [equiv, hf, map_zero]
    exact DFunLike.congr_fun h a
  obtain ⟨X, q, i, ep, hi⟩ := realize_surjection L surj stable
  refine ⟨X, i, fun g f => ?_⟩
  obtain ⟨u, rfl⟩ := Projective.factors f q
  rw [← Category.assoc, hi, hi, equiv]

end CatLib.ProjectiveHom
