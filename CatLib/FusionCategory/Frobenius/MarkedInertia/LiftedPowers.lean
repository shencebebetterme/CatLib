/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:44:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.LiftedFractions

/-! # Powers of root ratios fixed on the Witt lift
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}

namespace Layer

variable (A : Layer m a y L f) (B : LiftData k m a y c Y)

variable [IsAlgClosed k] {g : Gal(K/(fieldOf k a))}

theorem residual_ratio (d b : E) {r : ℕ} (eq : A.phase d g ^ r = 1) (one : a b = 1) :
    g ((y d / y b).val ^ r) = (y d / y b).val ^ r := by
  have e (t : E) (v : A.phase t g ^ r = 1) : g ((y t).val ^ r) = (y t).val ^ r := by
    rwa [phase_eq,div_pow,div_eq_one_iff_eq (pow_ne_zero r (y t).ne_zero),← map_pow] at v
  rw [Units.val_div_eq_div_val,div_pow,map_div₀,e d eq,e b (by rw [A.phase_constant one,one_pow])]

include B in
omit [CharP k p] [PerfectRing k p] [PerfectRing K p] in
theorem lift_ratio (d b : E) {r : ℕ} (eq : A.phase d g ^ r = 1) (one : a b = 1) :
    lift p (action (fieldOf k a)) g ((Y d / Y b).val ^ r) = (Y d / Y b).val ^ r := by
  apply root_unique (r := constantCoeff) _ _ _ B.tame
  · rw [← map_pow,← pow_mul,mul_comm r,pow_mul,ratio_power B.root,map_pow]
    have inv : (c d / c b).val ∈ invariants (lift p (action (fieldOf k a))) := by
      rw [div_eq_mul_inv,Units.val_mul]
      exact Subring.mul_mem _ (B.fixed d) (inv_unit _ (B.fixed b))
    rw [inv g]
  · rw [Witt.residue,map_pow,B.valueRoot]
    exact A.residual_ratio _ _ eq one
  · rw [map_pow,B.valueRoot]
    exact pow_ne_zero _ (Units.ne_zero _)

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    [IsAlgClosed K]

theorem action_power (U : A.Algebraized B) (d b : E) {r : ℕ}
    (eq : A.phase d g ^ r = 1) (one : a b = 1) :
    let z : A.total B := ⟨_,A.total_root B d b⟩
    U.cover.stable.action g (z^r) = z^r :=
  Subtype.ext (A.lift_ratio B _ _ eq one)

end Layer

end CatLib.Frobenius.External.Companion.Specialization.Arrangement
