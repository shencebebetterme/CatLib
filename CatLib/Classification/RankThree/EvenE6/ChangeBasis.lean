/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:05:49 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Rescale
public import CatLib.Classification.RankThree.EvenE6.Anticommuting
public import CatLib.Classification.RankThree.EvenE6.Sign
public import CatLib.FusionCategory.FusionMultiplicity.SingleVertex

/-! # Changing the basis of the repeated output of the square

All changes of the two-dimensional basis are honest full vertex gauges.
They leave the scalar normalization fixed and conjugate both involutions
in the same basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6.Gauge
open Matrix FusionMultiplicity
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def repeated : rules.GaugeVertex := ⟨(2,2,2),by decide⟩

theorem full : ∀ i, rules.allows 2 2 2 i := by decide

def repeatedSlots : Slot ≃ rules.VertexSlots repeated :=
  rules.fullVertexSlots repeated full

/-- The identity at every vertex except `x ⊗ x → x`. -/
def basisChange (U : Twoˣ) : Gauge :=
  rules.singleVertexGauge repeated full U

variable (U : Twoˣ)

theorem basis_action (a b c : Label) :
    (rules.vertexAction ℂ a b c (basisChange U)).val =
      if (a,b,c) = (2,2,2) then U.val else 1 :=
  rules.singleVertex_action repeated full U a b c

variable (R : Solution)

private theorem fixed (a b c d x y : Label)
    (l : (a,b,x) ≠ (2,2,2)) (m : (x,c,d) ≠ (2,2,2))
    (r : (b,c,y) ≠ (2,2,2)) (t : (a,y,d) ≠ (2,2,2)) :
    (basisChange U • R).forward a b c d x y = R.forward a b c d x y :=
  R.singleVertex_fixed repeated full U a b c d x y l m r t

theorem basis_base (h : (coordinates R).Base) :
    (coordinates (basisChange U • R)).Base := by
  refine ⟨?_,?_,?_⟩
  · exact (congrFun (congrFun (fixed U R 1 1 2 2 0 2 (by decide) (by decide) (by decide)
      (by decide)) (0,0)) (0,0)).trans h.yyx
  · exact (congrFun (congrFun (fixed U R 2 1 2 0 2 2 (by decide) (by decide) (by decide)
      (by decide)) (0,0)) (0,0)).trans h.xyx₀
  · exact (congrFun (congrFun (fixed U R 2 2 1 0 1 2 (by decide) (by decide) (by decide)
      (by decide)) (0,0)) (0,0)).trans h.xxy₀

theorem basis_A :
    (coordinates (basisChange U • R)).A * U.val = U.val * (coordinates R).A := by
  have e := R.vertex_intertwines (basisChange U) 2 1 2 2 2 2
  simp [basis_action] at e
  exact Rules.Slots.intertwine false false 0 0 U.val e

theorem basis_F :
    (coordinates (basisChange U • R)).F * U.val = U.val * (coordinates R).F := by
  have e := R.vertex_intertwines (basisChange U) 1 2 2 2 2 2
  simp [basis_action] at e
  exact Rules.Slots.intertwine false true 0 0 U.val e

theorem exists_standard (h : (coordinates R).Base) (m : (coordinates R).M 0 0 ≠ 0) :
    ∃ u : Gauge, (coordinates (u • R)).Base ∧
      (coordinates (u • R)).A = signMatrix ∧ (coordinates (u • R)).F = swapMatrix := by
  have P := Coordinates.pentagon R
  have z := P.scalars h m
  obtain ⟨u,a,f⟩ := normalize_involutions (P.A_sq z) (P.F_sq z) (P.FA (P.sign z (Coordinates.M_unit R)))
  exact ⟨basisChange u,basis_base u R h,
    u.isUnit.mul_left_inj.mp ((basis_A u R).trans a),
    u.isUnit.mul_left_inj.mp ((basis_F u R).trans f)⟩

end CatLib.EvenE6.Gauge
