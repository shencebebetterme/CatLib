/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:52:03 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBSpinRows
public import CatLib.Modular.WZW.TypeBSpinExterior

/-! # Spin and exterior probes interpolate the type B integral columns -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
set_option backward.isDefEq.respectTransparency false

variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => DynkinType.B n hn
local notation "J" => Fin (n+1)

theorem elementary_spin_independent (r : ℕ) (R : Finset J) (hr : R.card ≤ r+1)
    (hR : 0 ∈ R) (f : J → ℂ)
    (he : ∀ m < r, ∑ j ∈ R, f j * elementary hn k (exterior hn hk j.val).val m = 0)
    (hs : ∑ j ∈ R, f j * (T).probeValue k (spin hn (show 1 ≤ k by omega)).integrableModule
      (exterior hn hk j.val).val = 0) : ∀ j ∈ R, f j = 0 := by
  simp only [spin_probe_exterior hn hk] at hs
  exact elementary_cos_independent hn hk r R hr hR f he hs

end CatLib.WZW.TypeB
