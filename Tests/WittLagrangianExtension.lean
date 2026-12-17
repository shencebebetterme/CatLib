/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:19:25 +08:00
-/
import CatLib.FusionCategory.Witt.LagrangianExtension

/-! # Clients for extending a connected étale algebra and condensing a center -/

noncomputable section
open CatLib CategoryTheory CatLib.Witt
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y : Model k} (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

example (c : IsCenter X) :
    ∃ (L : Mon X.C) (f : Mon.mk A ⟶ L), IsLagrangianAlgebra k L.X ∧ IsSplitMono f.hom :=
  c.hasLagrangian.exists_embedding A h

example (c : IsCenter X) : IsCenter (X.condense A h) :=
  (isCenter_condense_iff X A h).mpr c

example (r : Reduces X Y) (l : HasLagrangian Y) : IsCenter X :=
  (isCenter_iff_hasLagrangian X).mpr (r.hasLagrangian_iff.mp l)

#print axioms CatLib.simpleActionOrbit.exists_algebraEmbedding
#print axioms CatLib.IsConnectedEtaleAlgebraObject.exists_fullCenter_extension
#print axioms CatLib.LocalModules.ambientAlgebra_lagrangian_iff
#print axioms CatLib.Witt.HasLagrangian.exists_embedding
#print axioms CatLib.Witt.HasLagrangian.condense
#print axioms CatLib.Witt.hasLagrangian_condense_iff
#print axioms CatLib.Witt.Reduces.isCenter_iff
