/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.FiniteAntipode
public import CatLib.HopfAlgebra.QuasiRep.TransportAntipode
public import CatLib.TensorCategory.Reconstruction.Quasi.RigidityCriterion

/-! # Two characterizations of finite quasi-Hopf algebras

Peter Schauenburg (2002). [Source](https://arxiv.org/abs/math/0207069)

Recover a quasi-antipode on a finite quasi-bialgebra from right rigidity of its finite modules.

[Paper 78 · scope and proofs](../../docs/papers/Reconstruction.md#p78)
-/

open CategoryTheory CatLib

#check QuasiAntipode.pullback
#check QuasiBialgebra.quasiAntipodeOfRightRigid
#check QuasiBialgebra.isQuasiHopf_iff_rightRigid
#check QuasiBialgebra.isQuasiHopf_iff_rigid
#check QuasiAntipode.bijective
