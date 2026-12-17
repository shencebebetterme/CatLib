/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:49:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.Induction
public import CatLib.TensorCategory.Module.FullCenterAlgebra

/-! # The full center of an internal algebra in a split fusion category

Central induction gives the right adjoint used in the equalizer construction.
The representing object carries its canonical commutative algebra structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- For any algebra `A`, form the commutative full center in `Z(C)`
by equalizing the two actions on central induction of `A`. -/
def ofFusion (A : C) [MonObj A] : FullCenter A :=
  ofAdjunction A (FusionCategory.centralInductionAdjunction k C)

end CatLib.FullCenter
