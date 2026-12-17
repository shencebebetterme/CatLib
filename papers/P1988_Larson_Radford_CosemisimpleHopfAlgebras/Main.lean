/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingTrace
public import CatLib.HopfAlgebra.LarsonRadfordCriterion
public import CatLib.HopfAlgebra.LarsonRadfordInvolutive

/-! # Finite-dimensional cosemisimple Hopf algebras in characteristic 0 are semisimple

Richard G. Larson and David E. Radford (1988). [Source](https://doi.org/10.1016/0021-8693(88)90107-X)

In characteristic zero, relate cosemisimplicity to involutivity and semisimplicity of finite-dimensional representations.

[Paper 80 · scope and proofs](../../docs/papers/Reconstruction.md#p80)
-/

open CategoryTheory CatLib

#check IntegralPairing.larson_radford
#check IntegralPairing.antipode_sq_eq_one
#check IntegralPairing.antipode_sq_of_cosemisimple
#check IntegralPairing.semisimple_pair_of_involutive
#check IntegralPairing.cosemisimple_iff_involutive
#check IntegralPairing.cosemisimple_iff_semisimple_representations
