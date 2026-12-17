/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:58:05 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.CanonicalEmbedding

/-! # The canonical copower comparison for descent over `Rep(G)` -/

noncomputable section
open CategoryTheory CatLib CatLib.Deequivariantization

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
    {C : Type*} [Category* C] [FusionCategory k C]
    (J : FDRep k G ⥤ Center C) [J.Braided] [J.Additive] [J.Linear k]

local notation "U" => (J ⋙ Center.forget C)
local notation "Q" => CategoryTheory.Equivalence.functor (centralRecovery J)

example :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    letI := canonicalRepBraided J
    ∃ e : J ⋙ FusionCenter.mapEquivalence (Q) ≅ canonicalRep J, e.hom.IsMonoidal :=
  ⟨centralRecoveryIso J, centralRecoveryIso_monoidal J⟩

example :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    letI := canonicalRepBraided J
    CentralSquare J (canonicalRep J) (Q) := centralRecoverySquare J

#print axioms CentralMonObj.monoidalLinear
#print axioms canonicalRepBraided
#print axioms centralRecoveryIso
#print axioms centralRecoveryIso_monoidal
#print axioms moduleColumn_centralRecoveryIso
#print axioms centralRecoverySquare
