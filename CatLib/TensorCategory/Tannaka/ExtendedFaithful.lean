/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:29:37 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ExtendedTensor
public import CatLib.TensorCategory.Tannaka.Parity
public import Mathlib.Algebra.Category.ModuleCat.Descent

/-! # Detecting linear and tensor structures by scalar extension -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.FieldExtension

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- Scalar extension on modules in the universe of the two fields. -/
abbrev extension : ModuleCat.{u} k ⥤ ModuleCat.{u} K :=
  ModuleCat.extendScalars (algebraMap k K)

local notation "E" => extension k K

theorem faithfullyFlat : (algebraMap k K).FaithfullyFlat :=
  RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance

theorem conservative : (E).ReflectsIsomorphisms :=
  ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat (faithfullyFlat k K)

theorem exact : PreservesFiniteLimits E :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (faithfullyFlat k K).flat

theorem vector_injective (V : ModuleCat.{u} k) :
    Function.Injective (vector (algebraMap k K) V) := by
  intro x y h
  apply Module.eval_apply_injective k
  apply LinearMap.ext
  intro φ
  apply (algebraMap k K).injective
  exact (form_vector (algebraMap k K) V φ x).symm.trans
    ((congrArg (form (algebraMap k K) V φ) h).trans (form_vector (algebraMap k K) V φ y))

theorem faithful : (E).Faithful where
  map_injective {V W} {f g} h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply vector_injective k K W
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (vector (algebraMap k K) V x)

theorem linear : (E).Linear k where
  map_smul {V W} f r := by
    apply vector_ext (algebraMap k K) V
    intro x
    let := (algebraMap k K).toAlgebra
    change (1 : K) ⊗ₜ[k] (r • f x) = algebraMap k K r • ((1 : K) ⊗ₜ[k] f x)
    rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one,
      smul_eq_mul,mul_one]

theorem braiding (V W : ModuleCat.{u} k) :
    μ E V W ≫ (E).map (β_ V W).hom =
      (β_ ((E).obj V) ((E).obj W)).hom ≫ μ E W V := by
  apply tensor_ext (algebraMap k K) V W
  intro x y
  rw [ModuleCat.comp_apply,ModuleCat.comp_apply,tensorator_vector,map_vector]
  exact (tensorator_vector (algebraMap k K) W V y x).symm

end CatLib.Tannaka.FieldExtension
