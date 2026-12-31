/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:13:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundaryWordBound
public import CatLib.FusionCategory.Frobenius.FiniteCommutant

/-! # A finite linear system for each five-point cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open External

variable {ρ : Representation ℂ (Ordered r 5) V}

/-- Unknowns are a tuple of endpoint primitives and a tuple at the corners.
Only two generators are used in the endomorphism equations. -/
def LinearTest (b : cocycles₁ (Rep.of ρ)) : Prop :=
  ∃ v ∈ Words.stage (boundary b) (10 * finrank ℂ V),
    basisTest (boundary b) v ∧
    diff (faces ρ) v (Four.zero r) = boundary b (Four.zero r) ∧
    ∃ u, Fits b v u

theorem linear_iff (hr : 0 < r) (s : EdgeSemisimple ρ Five.chart)
    (b : cocycles₁ (Rep.of ρ)) : LinearTest b ↔ Intrinsic b := by
  unfold LinearTest Intrinsic
  simp_rw [word_test hr (faces_ss s) (boundary_bound b),basisTest_iff,and_assoc]

/-- Alternatively, start from any normalized four-point lift. All that
remains is to translate it by a first-endpoint invariant in the short
word span of its residual cocycle. -/
theorem translate_iff {b : cocycles₁ (Rep.of ρ)} {w}
    (h : Core (boundary b) w) (start : diff (faces ρ) w (Four.zero r) = boundary b (Four.zero r)) :
    Intrinsic b ↔ ∃ t ∈ Words.stage (shift (boundary b) w) (10 * finrank ℂ V),
      faces ρ (Four.zero r) t = t ∧ ∃ u, Fits b (w+t) u := by
  have bound := (Submodule.finrank_mono (show (support (shift (boundary b) w)).toSubmodule ≤
    (support (boundary b)).toSubmodule from shift_le h.mem)).trans (boundary_bound b)
  rw [Words.full _ bound]
  constructor
  · rintro ⟨v,m,z,u,k⟩
    refine ⟨v-w,m w h.mem,?_,u,by simpa using k⟩
    dsimp only [diff] at start z
    rw [map_sub,eq_add_of_sub_eq z,eq_add_of_sub_eq start,add_sub_add_left_eq_sub]
  rintro ⟨t,m,f,u,k⟩
  refine ⟨w+t,h.add m,?_,u,k⟩
  rw [diff,map_add,f,add_sub_add_right_eq_sub]
  exact start

def LinearTests (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Ordered r 5) V), ρ.IsSemisimpleRepresentation →
    ∀ b : cocycles₁ (Rep.of ρ), LinearTest b

theorem finite_iff (hr : 0 < r) :
    PentagonTests r ↔ Edges r ∧ LinearTests r := by
  rw [intrinsic_iff hr]
  exact and_congr_right fun s =>
    ⟨fun h V _ _ _ ρ t b => (linear_iff hr (s _ _ t) b).mpr (h V ρ t b),
     fun h V _ _ _ ρ t b => (linear_iff hr (s _ _ t) b).mp (h V ρ t b)⟩

end CatLib.Frobenius.Hodge.Weighted
