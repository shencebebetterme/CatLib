/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:01:21 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Realization
public import CatLib.Models.IzumiXu.Shape
public import CatLib.FusionCategory.NearGroup.Invariants

/-! # Two tensor invariants for Izumi–Xu specializations

Either generator of the pointed part gives the same mixed entry.
The additive equivalence supplied by the near-group invariants therefore
preserves the cubic phase as well as the trace of the exceptional line.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity FusionTable TensorCategory FusionCenter
open CatLib.IzumiXu.Classification
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (s : Branch) (σ τ : ℂ ≃+* ℂ)

theorem mixed (g : Fin 3) (h : g ≠ 0) :
    (shape s).gXg (coefficients s σ) g g = σ omega := by
  change σ ((channels s).supported (F s) g.castSucc 3 g.castSucc 3
    (3,0,0) (3,0,0)) = _
  apply congrArg σ
  unfold F
  rw [(evaluation s).forward]
  have e : (channels s).supported (symbols s).numerator g.castSucc 3 g.castSucc 3
      (3,0,0) (3,0,0) = Coeff.phase Coeff.scale := by
    rcases (show g = 1 ∨ g = 2 by omega) with rfl | rfl <;> cases s <;> decide +kernel
  rw [e]
  norm_num [Coeff.phase,Coeff.scale,Coeff.value,Coeff.realPart,Coeff.ground]

variable {s σ τ} (E : Space s σ ≌ Space s τ) [E.functor.Monoidal] [E.functor.Linear ℂ]
include E

theorem phase_eq : σ omega = τ omega := by
  obtain ⟨α,h⟩ := (shape s).bicharacter_equiv (shape s) E
  have ne : α 1 ≠ 0 := by rw [← map_zero α]; exact α.injective.ne (by decide)
  exact (mixed s σ 1 (by decide)).symm.trans ((h 1 1).trans (mixed s τ _ ne))

theorem dimension_eq : σ ((s.mult:ℂ) + t s) = τ ((s.mult:ℂ) + t s) := by
  have e := (shape s).star_trace (shape s) E (pairing s σ) (pairing s τ)
  exact (loop s σ).symm.trans (e.trans (loop s τ))

omit E in
theorem necessary (H : IsTensorEquivalent ℂ (Space s σ) (Space s τ)) :
    σ omega = τ omega ∧ σ ((s.mult:ℂ) + t s) = τ ((s.mult:ℂ) + t s) := by
  obtain ⟨e,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp H
  exact ⟨phase_eq e,dimension_eq e⟩

end CatLib.IzumiXu.Galois
