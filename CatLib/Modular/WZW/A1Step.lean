/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:53:37 +08:00
-/
module

public import CatLib.Modular.WZW.RibbonProjection

/-! # The fundamental tensor rule on the A₁ alcove

The rule for tensoring a positive label with the fundamental one
has two terms in the interior and one at the level wall. At level
zero the fundamental label is absent.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A1Step
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] DynkinType.projectedTensorCategoryA1 Abelian.hasFiniteBiproducts

local instance (k : ℕ) : HasBinaryBiproducts (DynkinType.AmbientQuotientA1 k) :=
  hasBinaryBiproducts_of_finite_biproducts _

local instance (k : ℕ) (X Y : DynkinType.AmbientQuotientA1 k) :
    HasBinaryBiproduct X Y := HasBinaryBiproducts.has_binary_biproduct _ _

/-- The projected alcove line, indexed by its nonnegative highest coordinate. -/
abbrev V (k n : ℕ) (hn : n ≤ k) : DynkinType.AmbientQuotientA1 k :=
  ((Weight.equivA1 k).symm ⟨n, Nat.lt_succ_of_le hn⟩).projectedAlcoveA1

/-- Tensoring by the first fundamental representation. The unit case follows
from the identification of the vacuum object with the tensor unit. -/
structure Rule (k : ℕ) : Prop where
  interior (hk : 0 < k) (n : ℕ) (hn : n+2 ≤ k) :
    Nonempty (V k 1 hk ⊗ V k (n+1) (by omega) ≅ V k n (by omega) ⊞ V k (n+2) hn)
  wall (hk : 0 < k) :
    Nonempty (V k 1 hk ⊗ V k k le_rfl ≅ V k (k-1) (by omega))

theorem rule_zero : Rule 0 where
  interior hk := (lt_irrefl 0 hk).elim
  wall hk := (lt_irrefl 0 hk).elim

end CatLib.WZW.A1Step
