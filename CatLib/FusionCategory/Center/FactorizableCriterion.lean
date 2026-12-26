/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:45:48 +08:00
-/
module

public import CatLib.FusionCategory.Center.DeligneFactorization
public import CatLib.FusionCategory.NonsphericalNondegeneracy

/-! # Factorizability and the Müger center of a braided fusion category (EGNO 8.20.12) -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C] [BraidedFusionCategory k C]
variable {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
  (T : DeligneTensorProduct.{u,u+1} k C C P)

omit [IsAlgClosed k] in
/-- Full faithfulness already detects triviality of the Müger center. -/
theorem muger_of_fullyFaithful_centerLift (ff : (centerLift k C T).FullyFaithful) :
    IsMugerNondegenerate C :=
  trivialMuger_of_fullyFaithful k C T ff

/-- Factorizability is equivalent to a trivial Müger center in any characteristic. -/
theorem isFactorizable_iff_muger : IsFactorizable k C T ↔ IsMugerNondegenerate C :=
  isFactorizable_iff_muger_finite k C T

end CatLib.FusionCenter
