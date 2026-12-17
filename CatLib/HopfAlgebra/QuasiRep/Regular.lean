/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:02:38 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.GlobalDimension
public import CatLib.TensorCategory.RegularImageConsequences

/-! # The regular projective as the regular module (EGNO 6.2.5–6)

A quasi-fiber functor is corepresented by a projective. Its multiplicities
are the fiber dimensions of the simples, hence the dimensions defining the
integral regular object. In representations the resulting universal vector
generates freely over the given algebra.
-/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace QuasiFiberStructure
variable {C : Type*} [Category* C] [FiniteTensorCategory k C] [Finite (SimpleClass C)]
    {F : C ⥤ ModuleCat.{u} k} (J : QuasiFiberStructure k F)
    (P : SimpleProjectiveCovers C) (h : P.IsIntegral k)

include J in
/-- Evaluation on a universal vector of the regular object identifies its fiber
with the entire endomorphism algebra. -/
theorem exists_regular_vector :
    ∃ x : F.obj (P.integralRegularObject k h),
      Function.Bijective (endEvaluation F (P.integralRegularObject k h) x) := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.preservesFiniteColimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨T, ht, e, he⟩ := FiniteAbelianCategory.vectorFunctor_represented_by_projective k F
  have dim (i : SimpleClass C) : Module.finrank k (T ⟶ i.rep) = (h i).choose := by
    apply Nat.cast_injective (R := ℝ)
    rw [(e i.rep).finrank_eq, ← (h i).choose_spec, P.fpDim_eq_dimensionCharacter k]
    exact J.finrank_eq_fpDim i.rep
  let u : T ≅ P.integralRegularObject k h :=
    P.decomposition k (split_of_isAlgClosed C k) T ≪≫ eqToIso (congrArg P.biproduct (funext dim))
  let t := e T (𝟙 T)
  refine ⟨(F.map u.hom).hom t, ?_⟩
  have eq : endEvaluation F (P.integralRegularObject k h) ((F.map u.hom).hom t) =
      (F.map u.hom).hom ∘ₗ endEvaluation F T t := by
    refine LinearMap.ext fun a => ?_
    exact congrArg (fun g => ModuleCat.Hom.hom g t) (a.asHom.naturality u.hom)
  rw [eq]
  exact (F.mapIso u).toLinearEquiv.bijective.comp (endEvaluation_bijective F e he)

end QuasiFiberStructure

end CatLib
