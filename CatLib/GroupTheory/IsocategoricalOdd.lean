/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:35:41 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalGroup

/-! # Odd powers of a transgressed group law

Raising the tensorator to the nth power for n = 2m+1 and multiplying by
the mth power of the invariant alternating pairing preserves its skew
ratio. This new choice raises the group correction to the nth power.
-/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A

def form : (W) →* (W) →* ℂˣ :=
  MonoidHom.mk' (fun χ => MonoidHom.mk' (fun ψ : W => ψ (D.R χ)) (by intros; rfl))
    (fun χ ψ => MonoidHom.ext fun ρ => by simp)

namespace System
variable {D} (S : D.System) (n : ℕ) (odd : Odd n)

def raised (odd : Odd n) : D.System where
  j := S.j ^ n * D.form ^ odd.choose
  skew χ ψ := by
    change ψ (D.R χ) = (S.j ψ χ ^ n * χ (D.R ψ) ^ odd.choose) /
      (S.j χ ψ ^ n * ψ (D.R χ) ^ odd.choose)
    have e : χ (D.R ψ) = (ψ (D.R χ))⁻¹ := by rw [S.skew,S.skew,inv_div]
    rw [mul_div_mul_comm,← div_pow,← S.skew,e,inv_pow,div_eq_mul_inv,← sq,inv_pow,← pow_mul]
    have eq (z : ℂˣ) : z^n = z * z^(odd.choose*2) := by
      conv_lhs => rw [odd.choose_spec,pow_succ',mul_comm 2]
    rw [eq,mul_inv_cancel_right]
  u x χ := S.u x χ ^ n
  unit χ := by rw [S.unit,one_pow]
  law x χ ψ := by
    change _ = (S.j (D.act x χ) (D.act x ψ) ^ n * D.act x ψ (D.R (D.act x χ)) ^ odd.choose) /
      (S.j χ ψ ^ n * ψ (D.R χ) ^ odd.choose)
    rw [D.act_fixed,mul_div_mul_right_eq_div,← mul_pow,← div_pow,S.law,div_pow]

variable [Finite G]
theorem raised_correction (x y : K) :
    (S.raised n odd).correction x y = S.correction x y ^ n := by
  apply character_ext D (x*y)
  intro χ
  rw [correction_spec,map_pow,correction_spec,div_pow,mul_pow]
  rfl

end System
end Datum
end CatLib.Isocategorical
