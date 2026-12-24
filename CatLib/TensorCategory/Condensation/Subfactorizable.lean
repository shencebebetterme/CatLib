/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:49:55 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurModel

/-! # Subfactorizable fusion bialgebras

Liu–Palcoux–Wu, Definition 7.3. The categorical formulation asks
for a dagger Frobenius algebra in a rigid C*-tensor category with
scalar unit and a trace-preserving identification of its Fourier pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open CategoryTheory Category MonoidalCategory MonObj QuantumSchur
universe v u

def Subfactorizable {I B : Type*} [Fintype I] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (P : FusionBialgebra I B) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear ℂ C)
    (_ : CStarCategory C) (_ : MonoidalCategory C) (_ : MonoidalPreadditive C)
    (_ : MonoidalLinear ℂ C) (_ : UnitaryMonoidalCategory C) (_ : RigidCategory C)
    (s : ScalarUnit C) (A : C) (_ : MonObj A) (frob : IsBimoduleComultiplication (dagger μ[A]))
    (E : Coordinates I A), Nonempty (Model E s frob P)

end CatLib.FusionBialgebra
