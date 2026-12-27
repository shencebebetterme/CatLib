/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:42:51 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.FRT.Braiding

open CatLib CategoryTheory LeftComod TensorProduct Coalgebra

universe u
variable {k H : Type u} [Field k] [Ring H]

example [Bialgebra k H] (c : BraidedCategory (LeftComod k H)) (a b : H) :
    ((braidingEquiv k H).symm c).R.val (a ⊗ₜ[k] b) =
      LinearMap.mul' k k (TensorProduct.map counit counit
        ((c.braiding (regular k H) (regular k H)).hom.1 (b ⊗ₜ[k] a))) :=
  braidingEquiv_symm_apply c a b

example [HopfAlgebra k H] (q : CoquasitriangularStructure k H) (X Y : LeftComod k H) :
    ((braidingEquiv k H q.toCoquasitriangularForm).braiding X Y).hom.1 =
      q.leftCrossing X.comodule Y.comodule :=
  (braidingEquiv_apply _ X Y).trans (q.leftCrossing_eq_braidMap _ _).symm

#check FRTAlgebra.existsUnique_braiding
