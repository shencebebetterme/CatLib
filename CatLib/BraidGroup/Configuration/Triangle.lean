/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:22:35 +08:00
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-! # A path triangle parametrized by a square -/

@[expose] public section

open scoped unitInterval

namespace CatLib.PlaneConfiguration

theorem triangle {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (r : Path x z)
    (H : I × I → X) (hc : Continuous H)
    (h0 : ∀ s, H (s,0) = p s) (h1 : ∀ t, H (1,t) = q t)
    (h2 : ∀ s, H (s,1) = z) (h3 : ∀ t, H (0,t) = r t) :
    (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q) =
      Path.Homotopic.Quotient.mk r := by
  let : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace ⟨0,by simp⟩
  let a : Path ((0,0) : I × I) (1,0) := ⟨⟨fun t => (t,0),by fun_prop⟩,rfl,rfl⟩
  let b : Path ((1,0) : I × I) (1,1) := ⟨⟨fun t => (1,t),by fun_prop⟩,rfl,rfl⟩
  let c : Path ((0,0) : I × I) (0,1) := ⟨⟨fun t => (0,t),by fun_prop⟩,rfl,rfl⟩
  let d : Path ((0,1) : I × I) (1,1) := ⟨⟨fun t => (t,1),by fun_prop⟩,rfl,rfl⟩
  have ht := (SimplyConnectedSpace.paths_homotopic (a.trans b) (c.trans d)).map ⟨H,hc⟩
  have h := ht.pathCast ((h0 0).trans p.source).symm (h2 1).symm
  have hL : ((a.trans b).map hc).cast ((h0 0).trans p.source).symm (h2 1).symm = p.trans q := by
    ext t
    simp only [Path.cast_coe, Path.map_trans, Path.trans_apply]
    split <;> first | apply h0 | apply h1
  have hR : ((c.trans d).map hc).cast ((h0 0).trans p.source).symm (h2 1).symm =
      r.trans (Path.refl z) := by
    ext t
    simp only [Path.cast_coe, Path.map_trans, Path.trans_apply]
    split <;> first | apply h3 | apply h2
  rw [hL,hR] at h
  exact Quotient.sound (h.trans (Path.Homotopic.trans_refl _))

end CatLib.PlaneConfiguration
