/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:44:16 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.CubicPhase
public import CatLib.Classification.RankFour.IzumiXu.Loop
public import CatLib.FusionCategory.NearGroup.WeylNormalization
public import CatLib.FusionCategory.NearGroup.ReducedBasis

/-! # Standardized associators in the two C₃ rows -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

variable {D : Type} (coord : Group × D ≃ Slots s)

/-- The consequences of rigidity needed in addition to Weyl form. -/
structure Standard (R : Solution s) (ε : ℂ) : Prop extends (shape s).WeylForm R coord where
  vac : (shape s).cross R 0 0 ≠ 0
  sign : ε ^ 2 = 1
  mass : (Fintype.card Group : ℂ) * (shape s).cross R 0 0 ^ 2 +
    ε * (Fintype.card (Slots s) : ℂ) * (shape s).cross R 0 0 = 1

theorem exists_standard [Fintype D] (R : Solution s) [RigidCategory R.Space] :
    ∃ (U : (rules s).VertexGauge ℂ) (ε : ℂ), Standard s coord (U • R) ε ∧
      (shape s).gXg (U • R) = (shape s).gXg R ∧
      (shape s).cross (U • R) 0 0 = (shape s).cross R 0 0 := by
  obtain ⟨v,ε,t,q,i⟩ := vacuum_loop s R
  obtain ⟨U,w,b,c⟩ := (shape s).exists_normalized_weyl R coord v t q i
  refine ⟨U,ε,⟨w,?_,t,?_⟩,b,c⟩ <;> rwa [c]

variable {s coord} {R : Solution s} {ε : ℂ} (h : Standard s coord R ε)
include h

theorem Standard.cubic : Cubic ((shape s).gXg R 1 1) :=
  pair_cubic _ ((shape s).gXg_zero R) h.symmetric h.gXg_add h.separates

theorem Standard.pair (a b : Group) :
    (shape s).gXg R a b = phase ((shape s).gXg R 1 1) (a*b) :=
  pair_eq_phase _ ((shape s).gXg_zero R) h.symmetric h.gXg_add a b

theorem Standard.reduced [Fintype D] [DecidableEq D] (U : (Matrix D D ℂ)ˣ) :
    Standard s coord ((shape s).reducedGauge coord U • R) ε := by
  refine ⟨h.toWeylForm.rebase U,?_,h.sign,?_⟩
  · rw [NearGroup.reduced_vacuum]
    exact h.vac
  · rw [NearGroup.reduced_vacuum]
    exact h.mass

end CatLib.IzumiXu.Classification
