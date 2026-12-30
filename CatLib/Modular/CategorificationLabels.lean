/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:25:46 +08:00
-/
module

public import CatLib.Modular.Categorification
public import CatLib.FusionCategory.Grothendieck.MarkedCoefficients

/-! # Integral labels of a categorified modular datum

The basis marking, independently of the ribbon data, identifies the
unit and every fusion coefficient. Neither statement requires a choice
of a finite enumeration of the simple objects.
-/

@[expose] public section
namespace CatLib.ModularDimension
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C] [BraidedCategory C] {I : Type*} [Fintype I] [DecidableEq I]
    {D : ModularDatum k I} (Q : D.Categorification C)

theorem vacuum_label : Q.indices D.vacuum = fusionUnitClass k :=
  Q.toCategorification.indices_unitClass D.vacuum_basis

/-- The based ring of the modular datum gives the tensor multiplicities of the category. -/
theorem coeff_eq_multiplicity [IsAlgClosed k] (i j t : I) :
    D.based.coeff i j t =
      (fusionMultiplicity k (Q.indices i).rep (Q.indices j).rep (Q.indices t).rep : ℤ) :=
  Q.toCategorification.coeff_eq_multiplicity i j t

end CatLib.ModularDimension
