/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:09:43 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Pairing
public import CatLib.Modular.WZW.TypeE8Vector

/-! # Invariance of the adjoint probe at the second affine layer -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

include hk in
theorem adjoint_probe_affine (a : L) (ha : E₈.level a.val = k) :
    (8 : ℂ) + (∑ j, y k a.val j) = 8 + ∑ j, y k (a.val + E₈.adjointLabel) j := by
  let b : Weight E₈ (k+2) := ⟨a.val,a.property.trans (by omega)⟩
  obtain ⟨w,hw⟩ := (E₈.affineRelated_iff_secondLinked k adjoint_small b a.adjointSum).mpr
    (Or.inr (Or.inr ⟨ha,rfl⟩))
  rw [← adjoint_probe hk,← adjoint_probe hk]
  exact probeValue_affine (V).integrableModule hw

end CatLib.WZW.TypeE8
