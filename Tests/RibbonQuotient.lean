/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:25:24 +08:00
-/
import CatLib.TensorCategory.Ribbon.Quotient

/-! # Ribbon quotients without an abelian source -/

open CategoryTheory MonoidalCategory CatLib
noncomputable section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] (s : RibbonStructure C)

section Congruence
variable (r : HomRel C) [Congruence r] [TensorStable r]
local notation "F" => CategoryTheory.Quotient.functor r

example : (F).Braided := inferInstance

example (X : C) :
    (TensorStable.projectRibbon r s).θ.hom.app ((F).obj X) =
      (F).map (s.θ.hom.app X) := TensorStable.projectRibbon_twist r s X
end Congruence

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]
local notation "T" => s.toBraidingTwist.toPivotal.cyclicTrace k

example : (T).project.Braided := inferInstance
example : MonoidalLinear k (T).Quot := inferInstance

example (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ (T).Quot))) :=
  s.ribbonQuotient_unit_scalars k h

example (X Y : C) (a : k) :
    letI := s.ribbonQuotient k
    ((RibbonCategory.ribbon (C := (T).Quot)).trace
      (doubleBraiding ((T).project.obj X) ((T).project.obj Y)).hom).asHom =
      a • 𝟙 (𝟙_ (T).Quot) ↔ (s.trace (doubleBraiding X Y).hom).asHom = a • 𝟙 (𝟙_ C) :=
  s.ribbonQuotient_trace_eq_smul_iff k (doubleBraiding X Y).hom a

example {X Y : (T).Quot} (f : X ⟶ Y) :
    letI := s.ribbonQuotient k
    (∀ g : Y ⟶ X, SphericalCategory.trace (f ≫ g) = 0) → f = 0 :=
  s.ribbonQuotient_nondegenerate k f

#print axioms TensorStable.projectBraided
#print axioms TensorStable.projectRibbon
#print axioms TensorStable.projectRibbon_hopfLink
#print axioms RibbonStructure.ribbonQuotient_unit_scalars
#print axioms RibbonStructure.ribbonQuotient_trace_eq_smul_iff
#print axioms RibbonStructure.ribbonQuotient_nondegenerate
