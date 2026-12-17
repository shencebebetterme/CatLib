/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:01:28 +08:00
-/
import CatLib.TensorCategory.Distinguished.FactorizableUnimodular

open CategoryTheory CatLib CatLib.FusionCenter
universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
  [FiniteTensorCategory k C] [BraidedCategory C] {P : Type*} [Category* P]
  [Abelian P] [Linear k P] (T : DeligneTensorProduct.{v,max u v} k C C P)

example (factor : IsFactorizable k C T) : IsUnimodularCategory C :=
  isUnimodular_of_isFactorizable k C T factor

#print axioms simple_iso_of_exterior_swap
#print axioms simple_iso_unit_of_factorizable
#print axioms isUnimodular_of_isFactorizable
