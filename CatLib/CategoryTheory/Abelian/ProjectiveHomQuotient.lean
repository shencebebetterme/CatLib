/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:24:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TensorPresentation
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Realizing quotients of projective Hom spaces

A subspace of `Hom(U,B)` stable under precomposition by endomorphisms
of `U` is the kernel of `Hom(U,q)` for an epimorphism `q` out of `B`.
It is enough that `U` is projective and the Hom space is finite dimensional.
This is the presentation step of the reconstruction in EGNO 7.12.20.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveHom

open CategoryTheory Limits Preadditive
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    {U B : M} [Projective U] [FiniteDimensional k (U ⟶ B)]

/-- Realize an invariant subspace of a projective Hom space by imposing
one relation in the category for each basis element. -/
theorem exists_quotient (W : Submodule k (U ⟶ B))
    (stable : ∀ (a : U ⟶ U) (f : U ⟶ B), f ∈ W → a ≫ f ∈ W) :
    ∃ (X : M) (q : B ⟶ X), Epi q ∧ LinearMap.ker (Linear.rightComp k U q) = W := by
  classical
  let b := Module.finBasis k W
  let V (_ : Fin (Module.finrank k W)) := U
  let d : (⨁ V) ⟶ B := biproduct.desc (fun i => (b i).val)
  let q := cokernel.π d
  refine ⟨_, q, inferInstance, le_antisymm ?_ ?_⟩
  · intro f hf
    change f ≫ q = 0 at hf
    have ex := ShortComplex.exact_cokernel d
    let u : U ⟶ (⨁ V) := ex.liftFromProjective f hf
    have hu : u ≫ d = f := ex.liftFromProjective_comp f hf
    have sum : u ≫ d = ∑ i, (u ≫ biproduct.π V i) ≫ (b i).val := by
      conv_lhs => rw [← Category.comp_id u, ← biproduct.total]
      simp only [comp_sum, sum_comp, Category.assoc, d, biproduct.ι_desc]
    rw [← hu, sum]
    exact Submodule.sum_mem W fun i _ => stable _ _ (b i).property
  · intro f hf
    let L := (Linear.rightComp k U q).comp W.subtype
    have z : L = 0 := by
      apply b.ext
      intro i
      change (b i).val ≫ cokernel.π d = 0
      rw [← show biproduct.ι V i ≫ d = (b i).val from biproduct.ι_desc _ i,
        Category.assoc, cokernel.condition, comp_zero]
    exact DFunLike.congr_fun z (⟨f, hf⟩ : W)

/-- A surjective linear map with invariant kernel factors through a
linear isomorphism out of a representable quotient. -/
theorem realize_surjection {V : Type*} [AddCommGroup V] [Module k V]
    (L : (U ⟶ B) →ₗ[k] V) (surj : Function.Surjective L)
    (stable : ∀ (a : U ⟶ U) (f : U ⟶ B), L f = 0 → L (a ≫ f) = 0) :
    ∃ (X : M) (q : B ⟶ X) (i : (U ⟶ X) ≃ₗ[k] V), Epi q ∧ ∀ f, i (f ≫ q) = L f := by
  obtain ⟨X, q, epi, ker⟩ := exists_quotient (LinearMap.ker L) stable
  let p := Linear.rightComp k U q
  have h : Function.Surjective p := fun f => Projective.factors f q
  let i := (p.quotKerEquivOfSurjective h).symm.trans
    ((Submodule.quotEquivOfEq _ _ ker).trans (L.quotKerEquivOfSurjective surj))
  refine ⟨X, q, i, epi, fun f => ?_⟩
  change i (p f) = _
  simp only [i, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

end CatLib.ProjectiveHom
