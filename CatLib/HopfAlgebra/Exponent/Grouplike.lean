/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:00:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Characters

/-! # Grouplikes of the double and normalized Drinfeld powers -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

theorem factors {x : B} (h : IsGroupLikeElem k x) :
    ∃ b : GroupLike k H, ∃ c : GroupLike k D,
      x = ofDual k H c.val * ofAlgebra k H b.val := by
  obtain ⟨b,c,e⟩ := GroupLikeTensor.factors (h.map (orderedCoalgEquiv k H).symm)
  refine ⟨b,c,?_⟩
  have i := congrArg (orderedCoalgEquiv k H) e
  rw [CoalgEquiv.apply_symm_apply] at i
  exact i.trans (congrArg Units.val (dual_algebra_groupLike_commute k H b c).symm.eq)

theorem double_groupLike_power {x : B} (h : IsGroupLikeElem k x) :
    x ^ exponent k H = 1 := by
  obtain ⟨b,c,rfl⟩ := factors k H h
  have hc := orderOf_dvd_iff_pow_eq_one.mp (dual_dvd k H c)
  have hb := orderOf_dvd_iff_pow_eq_one.mp (groupLike_dvd k H b)
  have e : Commute (ofDual k H c.val) (ofAlgebra k H b.val) :=
    congrArg Units.val (dual_algebra_groupLike_commute k H b c).eq
  rw [e.mul_pow, ← map_pow, ← map_pow, ← GroupLike.val_pow, ← GroupLike.val_pow,
    hc, hb, GroupLike.val_one, GroupLike.val_one, map_one, map_one, one_mul]

/-- Both partial counits of the tensor power are normalized. Hence if it
is a product of grouplikes both factors are the unit. -/
theorem pure_power {n : ℕ} (b : GroupLike k H) (p : GroupLike k D)
    (h : tensorPower k H n = b.val ⊗ₜ[k] p.val) : power k H n = 1 := by
  have e (x : H) : (power k H n).ofConv x = p.val.ofConv x • b.val := by
    rw [← eval_tensorPower, h, eval_tmul]
  have hp : p.val.ofConv 1 = 1 := p.isGroupLikeElem_val.counit_eq_one
  have hb : b.val = 1 := by
    simpa only [power_at_one, hp, one_smul] using (e 1).symm
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  have w := power_counit k H n x
  rw [e, map_smul, b.isGroupLikeElem_val.counit_eq_one, smul_eq_mul, mul_one] at w
  rw [e, w, hb, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]

theorem grouplike_drinfeld {n : ℕ} (h : IsGroupLikeElem k ((U) ^ n)) : (U) ^ n = 1 := by
  obtain ⟨b,c,e⟩ := factors k H h
  apply (drinfeld_iff k H n).mpr
  apply pure_power k H b c⁻¹
  apply (code k H).injective
  rw [code_power, e, code_tmul, antipode_ofDual]
  have hc : dualCopAntipode k H (c⁻¹).val = c.val :=
    congrArg GroupLike.val (inv_inv c)
  rw [hc]

end CatLib.HopfExponent
