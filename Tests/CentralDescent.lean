/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:36:08 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.CentralEmbedding

/-! # Central descent intertwines the specified copy of `Rep(G)` -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.Deequivariantization
open CatLib.EquivariantObject

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
  {C : Type*} [Category* C] [FusionCategory k C]
  (J : FDRep k G ⥤ Center C) [J.Braided] [J.Additive] [J.Linear k]

local notation "U" => (J ⋙ Center.forget C)
local notation "Q" => CategoryTheory.Equivalence.functor (centralRecovery J)
local notation "K" => (J ⋙ FusionCenter.mapEquivalence (Q))

example :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    RepFrame (K) := recoveryRepFrame J

example :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    ∀ (H : FDRep k G ⥤ Center (Equivariant (U))) [H.Braided], RepFrame H →
      ∃ e : (K) ≅ H, e.hom.IsMonoidal := by
  let := moduleTensor J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  intro H _ a
  exact centralRecovery_over J H a

example [J.Full] [J.Faithful] :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    (K).FullyFaithful := by
  letI := moduleTensor J
  letI := action (U)
  letI := tensorAction J
  letI := centralRecoveryMonoidal J
  exact Functor.FullyFaithful.ofFullyFaithful _

#print axioms CatLib.Deequivariantization.moduleColumn_central
#print axioms CatLib.Deequivariantization.recovery_column_crossing
#print axioms CatLib.Deequivariantization.recovery_column_action
#print axioms CatLib.Deequivariantization.recovery_column_tensor
#print axioms CatLib.Deequivariantization.recovery_column_unit
#print axioms CatLib.Deequivariantization.recoveryRepFrame
#print axioms CatLib.Deequivariantization.centralRecovery_over
