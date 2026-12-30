/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:56 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.SingleBlock
public import CatLib.Classification.RankFive.Izumi.Action.Normalization
public import CatLib.Models.IzumiXu.Galois.Realization

/-! # Stabilizers commute with scalar automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Galois
variable {u : Gauge} (σ : ℂ ≃+* ℂ)

theorem vertex_map (u : Gauge) (a b c : Label) (i j : Fin 6) :
    vertex (mapGauge σ.toRingHom u) a b c i j = σ (vertex u a b c i j) := by
  unfold vertex
  rw [← map_vertex]
  rfl

theorem Fixes.forward (h : Fixes u) :
    mapGauge σ.toRingHom u • coefficients .six σ = coefficients .six σ := by
  rw [coefficients,← Rules.Recoupling.map_smul,show u • recoupling .six =
    recoupling .six from h]

theorem fixes_back (h : u • coefficients .six σ = coefficients .six σ) :
    Fixes (mapGauge σ.symm.toRingHom u) := by
  have e : (coefficients .six σ).map σ.symm.toRingHom = recoupling .six := by
    apply Rules.Recoupling.ext
    intro a b c d
    ext x y
    exact σ.symm_apply_apply _
  unfold Fixes
  rw [← e,← Rules.Recoupling.map_smul,h]

theorem Normalized.map (n : Normalized u) : Normalized (mapGauge σ.toRingHom u) := by
  refine ⟨fun g h => ?_,?_⟩
  · rw [scalar,vertex_map,← scalar,n.left g h,map_one]
  · rw [scalar,vertex_map,← scalar,n.loop,map_one]

variable {U : Matrix (Fin 2) (Fin 2) ℂ}

theorem SingleBlock.forward (h : SingleBlock u (block U)) :
    SingleBlock (mapGauge σ.toRingHom u) (block (U.map σ)) := by
  constructor
  · ext i j
    rw [vertex_map,h.exceptional]
    simp [block,apply_ite σ]
  · intro a b c p
    ext i j
    rw [vertex_map,h.trivial a b c p]
    simp [Matrix.one_apply,apply_ite σ]

theorem block_back (h : SingleBlock (mapGauge σ.symm.toRingHom u) (block U)) :
    SingleBlock u (block (U.map σ)) := by
  have t := h.forward σ
  have e a b c : vertex (mapGauge σ.toRingHom (mapGauge σ.symm.toRingHom u)) a b c =
      vertex u a b c := by
    ext i j
    rw [vertex_map,vertex_map,σ.apply_symm_apply]
  exact ⟨(e ..).symm.trans t.exceptional,fun a b c p => (e ..).symm.trans (t.trivial a b c p)⟩

end CatLib.IzumiXu.Action
