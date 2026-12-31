/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:52:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointFrobenius

/-! # Lifting a prescribed root in the special fiber -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement Polynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {l L : Type} [Field l] [Field L] [Algebra l L] {z : L}

variable {f : W →+* L} [IsAlgClosed N]

theorem lift_zero (p : Polynomial W) (m : p.Monic) (h : p.eval₂ f z = 0) :
    ∃ a : W, p.IsRoot a ∧ f a = z := by
  induction p using WellFounded.induction (measure (fun p : Polynomial W => p.natDegree)).wf with
  | h p ih =>
  by_cases e : p.natDegree = 0
  · rw [m.natDegree_eq_zero.mp e,eval₂_one] at h
    exact (one_ne_zero h).elim
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_aeval_eq_zero N p
    (fun b => e (Nat.eq_zero_of_le_zero (natDegree_le_of_degree_le (n := 0) (by simpa using b.le))))
  have a : IsIntegral W u := ⟨p,m,hu⟩
  obtain ⟨v,rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral a
  have r : p.IsRoot v := by
    apply (show Injective W.subtype from Subtype.val_injective)
    rw [map_zero,← eval_map_apply]
    rw [← eval_map_algebraMap] at hu
    exact hu
  obtain ⟨q,t⟩ := dvd_iff_isRoot.mpr r
  rw [t,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C,mul_eq_zero,sub_eq_zero] at h
  rcases h with h | h
  · exact ⟨v,r,h.symm⟩
  have mq : q.Monic := (monic_X_sub_C v).of_mul_monic_left (t ▸ m)
  obtain ⟨a,b,c⟩ := ih q (by
    change q.natDegree < p.natDegree
    rw [t,natDegree_mul (monic_X_sub_C v).ne_zero mq.ne_zero,natDegree_X_sub_C,Nat.add_comm]
    exact Nat.lt_succ_self _) mq h
  refine ⟨a,?_,c⟩
  rw [t,IsRoot,eval_mul,b,mul_zero]

theorem lift_parameter (v : W) (pos : 0 < m) (e : z ^ m = f v) :
    ∃ y : W, y ^ m = v ∧ f y = z := by
  obtain ⟨a,r,t⟩ := lift_zero (X ^ m - C v) (monic_X_pow_sub_C _ pos.ne')
    (f := f) (z := z) (by rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,e,sub_self])
  exact ⟨a,by simpa only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using r,t⟩

omit [IsAlgClosed N] in
theorem Coord.residual (c : Coord x t) (b : Fiber V W x l z) (a : W) (e : a.val = t) :
    Coord z (b.red a) := by
  let v : W := ⟨x,b.gauss.vars ()⟩
  have w : b.red v = z := b.on_x
  cases c
  · rw [show a = v from Subtype.ext e,w]; exact .zero
  · rw [show a = 1-v from Subtype.ext e,map_sub,map_one,w]; exact .one
  have nz : x ≠ 0 := W.valuation.ne_zero_iff.mp (by rw [unit_val b.gauss]; exact one_ne_zero)
  have m : a * v = 1 := Subtype.ext (by change a.val * x = 1; rw [e,inv_mul_cancel₀ nz])
  have d : b.red a = z⁻¹ := eq_inv_of_mul_eq_one_left (by
    refine (congrArg (b.red a * ·) w.symm).trans ?_
    rw [← map_mul,m,map_one])
  rw [d]
  exact .infinity

namespace Coord
variable (c : Coord x t) (b : Fiber V W x l z)
include c

def param (c : Coord x t) (b : Fiber V W x l z) : L :=
  b.red ⟨t,(c.gauss b.gauss).vars ()⟩

omit [IsAlgClosed N] in
theorem point : Coord z (c.param b) := c.residual b _ rfl

omit [IsAlgClosed N] in
theorem image (a : W) (e : a.val = t) : b.red a = c.param b :=
  congrArg b.red (Subtype.ext e)

omit [IsAlgClosed N] in
theorem argument {a : W} (e : a.val ^ m = t) : b.red a ^ m = c.param b :=
  (map_pow _ _ _).symm.trans (c.image b _ e)

omit [IsAlgClosed N] in
theorem fixed (d : RingAut N) (a : d x = x) : d t = t := by
  cases c
  · exact a
  · rw [map_sub,map_one,a]
  rw [map_inv₀,a]

end Coord

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
