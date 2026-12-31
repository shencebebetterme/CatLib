/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:01:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineCocycleCore

/-! # One twisted cocycle on the whole oriented boundary -/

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

abbrev Ends := Side × Bool

def face (r : ℕ) (i : Ends) : Ordered r 4 →* Ordered r 5 :=
  (side r i.1).comp (orient r i.2)

def faces (ρ : Representation ℂ (Ordered r 5) V) :
    Representation ℂ (Ordered r 4) (Ends → V) := bundle (fun i => ρ.comp (face r i))

def boundary (b : cocycles₁ (Rep.of ρ)) : cocycles₁ (Rep.of (faces ρ)) :=
  together (fun i => ρ.comp (face r i)) fun i => restrict b (face r i)

omit [FiniteDimensional ℂ V] in
theorem faces_ss (s : EdgeSemisimple ρ Five.chart) :
    (faces ρ).IsSemisimpleRepresentation := by
  apply bundle_ss
  rintro ⟨e,(_|_)⟩
  · exact s e.property
  exact Four.ss_reverse (fun _ : Unit => ρ.comp (side r e)) () (s e.property)

def Fits (b : cocycles₁ (Rep.of ρ)) (v : Ends → V) (u : Flag → V) : Prop :=
  ∀ e : Side, diff ρ (u (first e)) (x r e) = b (x r e) ∧
    diff ρ (u (last e)) (y r e) = b (y r e) ∧
    u (first e) - u (last e) = v (e,false) - v (e,true)

theorem fits_iff {μ : Weights (Ordered r 4)} {b : cocycles₁ (Rep.of ρ)} {u : Flag → V} :
    Fits b (lift μ (boundary b).val) u ↔ Corners μ ρ b u := by
  unfold Fits
  simp only [proj]
  rfl

def Intrinsic (b : cocycles₁ (Rep.of ρ)) : Prop :=
  ∃ v, Core (boundary b) v ∧ diff (faces ρ) v (Four.zero r) = boundary b (Four.zero r) ∧
    ∃ u, Fits b v u

def IntrinsicTests (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Ordered r 5) V), ρ.IsSemisimpleRepresentation →
    ∀ b : cocycles₁ (Rep.of ρ), Intrinsic b

theorem Tests.intrinsic (hr : 0 < r) (s : Edges r) (h : Tests r) : IntrinsicTests r := by
  intro W _ _ _ σ t b
  let f := faces σ
  have sf := faces_ss (s W σ t)
  let d : Sample r (Ends → W) :=
    ⟨repeatRep Ends σ,bundle_ss (fun _ => t),constant Ends b,f,sf,boundary b,0⟩
  obtain ⟨μ,m⟩ := h.common (Ends → W)
  have z := m d
  obtain ⟨u,hu⟩ := z.corners
  let i : Ends := (⟨(Polygon.S₀,Polygon.P,Polygon.Q),Polygon.side0⟩,false)
  refine ⟨_,lift_core hr sf (system_of_samples m) (boundary b),z.start,fun a => u a i,?_⟩
  apply fits_iff.mpr
  intro e
  obtain ⟨a,c,d⟩ := hu e
  have v := congrFun d i
  rw [Pi.sub_apply,Pi.sub_apply,proj,proj] at v
  exact ⟨congrFun a i,congrFun c i,v⟩

end CatLib.Frobenius.Hodge.Weighted
