/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:23:32 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.MarkedGrothendieckRing
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Unit and multiplicities of a marked fusion category

The unit is recovered directly from the marked integral basis. For
multiplicities we specialize the semisimple Grothendieck ring theorem,
without imposing any bound on the universes of the labels or objects.
-/

@[expose] public section
namespace CatLib.Categorification
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsMultifusionCategory k C]
    {ι A : Type*} [Ring A] {B : BasedRingData ι A} (Q : Categorification B k C)

/-- A categorification identifies the specified duality with right duality in `C`. -/
theorem indices_dual (i : ι) : Q.indices (B.dual i) = fusionDualClass k (Q.indices i) := by
  let := AdmitsMultitensor.ofExisting k C
  exact (Q.indices_dualClass k i).trans (SimpleClass.dual_eq_fusionDualClass k _)

end

variable {I A : Type*} [Ring A] {B : BasedRingData I A}
    {k : Type*} [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsFusionCategory k C]
    (Q : Categorification B k C)

/-- The labelled tensor unit is the basis vector representing `1`. -/
theorem basis_unitClass : B.basis (Q.indices.symm (fusionUnitClass k)) = 1 := by
  apply Q.ringEquiv.injective
  rw [Q.on_basis,Equiv.apply_symm_apply,GrothendieckRing.of_iso (fusionUnitClassRepIso k),
    GrothendieckRing.of_unit,map_one]

/-- A basis element equal to the unit has the vacuum label. -/
theorem indices_unitClass {i : I} (h : B.basis i = 1) :
    Q.indices i = fusionUnitClass k :=
  Q.indices.eq_symm_apply.mp (B.basis.injective (h.trans Q.basis_unitClass.symm))

/-- The based-ring equivalence identifies the integral coefficient of `c`
in `a b` with the dimension of the actual fusion space. -/
theorem coeff_eq_multiplicity [IsAlgClosed k] (a b c : I) :
    B.coeff a b c =
      (fusionMultiplicity k (Q.indices a).rep (Q.indices b).rep (Q.indices c).rep : ℤ) :=
  Q.coeff_eq_finrank k a b c

end CatLib.Categorification
