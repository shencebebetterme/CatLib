/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:51:50 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedAlgebra
public import Mathlib.Algebra.Category.ModuleCat.Algebra

/-! # The two scalar maps of a mixed algebra over an extension field

The filtered colimit defining the mixed algebra is naturally linear
over the field of the covectors. Its vector variable instead carries
a second action of that field. The two actions agree on the ground
field over which the functors are linear.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
variable {K : Type u} [Field K] {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : C ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]
    [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive]

omit [MonoidalCategory C] [F.Monoidal] [G.Monoidal] [EssentiallySmall.{u} C] in
/-- Additivity of the vector variable does not require the source
to be linear over the extension field. -/
theorem mixedCoeff_add {X : C} (x y : F.obj X) (φ : Dual K (G.obj X)) :
    mixedCoeff F G X (x + y) φ = mixedCoeff F G X x φ + mixedCoeff F G X y φ := by
  obtain ⟨Z,z,f,g,rfl,rfl⟩ := common_point F x y
  have e : (F.map (f + g)).hom z = (F.map f).hom z + (F.map g).hom z := by
    rw [F.map_add]
    rfl
  rw [← e, mixedCoeff_map, mixedCoeff_map, mixedCoeff_map,G.map_add,← map_add]
  apply congrArg (mixedCoeff F G Z z)
  exact LinearMap.ext fun v => map_add φ ((G.map f).hom v) ((G.map g).hom v)

namespace Mixed

/-- Scalar on the vector side of a matrix coefficient. -/
def sourceElem (r : K) := mixedCoeff F G (𝟙_ C) ((ε F).hom r) (η G).hom

omit [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive] in
theorem source_mul (r : K) (X : C) (x : F.obj X) (φ : Dual K (G.obj X)) :
    sourceElem F G r * mixedCoeff F G X x φ = mixedCoeff F G X (r • x) φ := by
  rw [sourceElem, coeff_mul,tensorVector_apply,← tensorForm_leftUnitor,← mixedCoeff_map,
    tensorVector_leftUnitor]

omit [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive] in
theorem mul_source (r : K) (X : C) (x : F.obj X) (φ : Dual K (G.obj X)) :
    mixedCoeff F G X x φ * sourceElem F G r = mixedCoeff F G X (r • x) φ := by
  rw [sourceElem, coeff_mul,tensorVector_apply,← tensorForm_rightUnitor,← mixedCoeff_map,
    tensorVector_rightUnitor]

omit [F.Additive] [G.Additive] in
/-- The second scalar map is central even before dividing by the odd ideal. -/
theorem commute_source (r : K) (a : Mixed F G) : Commute (sourceElem F G r) a := by
  obtain ⟨X,x,φ,rfl⟩ := exists_coeff F G a
  exact (source_mul F G r X x φ).trans (mul_source F G r X x φ).symm

/-- The second scalar map. -/
def source : K →+* Mixed F G where
  toFun := sourceElem F G
  map_one' := rfl
  map_mul' r s := by
    change sourceElem F G (r*s) = sourceElem F G r * mixedCoeff F G _ ((ε F).hom s) (η G).hom
    rw [source_mul,sourceElem,← map_smul]
    rfl
  map_add' r s := by rw [sourceElem,map_add,mixedCoeff_add]; rfl
  map_zero' := by
    have e : sourceElem F G (0+0) = sourceElem F G 0 + sourceElem F G 0 := by
      rw [sourceElem,map_add,mixedCoeff_add]; rfl
    exact (add_left_cancel (e.symm.trans (by rw [add_zero, add_zero])))

variable (k : Type*) [Field k] [Algebra k K] [Linear k C] [F.Linear k] [G.Linear k]

theorem source_ground (r : k) :
    source F G (algebraMap k K r) = algebraMap K (Mixed F G) (algebraMap k K r) := by
  have e : (F.map (r • 𝟙 (𝟙_ C))).hom ((ε F).hom 1) = (ε F).hom (algebraMap k K r) := by
    rw [F.map_smul,F.map_id,← mul_one (algebraMap k K r),← smul_eq_mul,map_smul]
    rfl
  change mixedCoeff F G _ ((ε F).hom (algebraMap k K r)) (η G).hom = _
  rw [← e,mixedCoeff_map,Algebra.algebraMap_eq_smul_one, one_eq,← map_smul]
  apply congrArg (mixedCoeff F G _ _)
  rw [G.map_smul,G.map_id]
  exact LinearMap.ext fun v => map_smul (η G).hom (algebraMap k K r) v

end Mixed
end CatLib.MatrixCoefficient
