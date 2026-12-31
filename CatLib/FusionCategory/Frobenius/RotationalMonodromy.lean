/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:56:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallRotations

/-! # Rotation bounds from the equations of a collision -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open scoped unitInterval
variable {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ}

open Shrinking Filter

variable {a : Ordered n} {A : Set (Fin n)} (hn : 0 < n) (h : Separated a A 0)

theorem lead_edge (e : Edge n) (good : Good V a) :
    ∃ c : ℂ, c ≠ 0 ∧ c ∈ V ∧ c⁻¹ ∈ V ∧ Converges towards
      (fun j t => ((rotate h (radius j) t).val e.val.1 - (rotate h (radius j) t).val e.val.2) /
        (if diff e ∈ vanishing A then spin (radius j) t else 1)) c := by
  have diff := good.diff _ _ e.2
  obtain ⟨nz,u,w⟩ := diff
  by_cases i : e.val.1 ∈ A <;> by_cases l : e.val.2 ∈ A
  · refine ⟨_,nz,u,w,fun t => ?_⟩
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => by
      simp only [rotate,swivel_val,i,l,ite_true,vanishing_iff,and_self,← mul_sub]
      rw [mul_div_cancel_left₀ _ (spin_ne _ _)])
  · obtain ⟨n,m,k⟩ := (good.value e.val.2).neg
    refine ⟨_,n,m,k,fun t => ?_⟩
    simpa only [rotate,swivel_val,i,l,ite_true,ite_false,vanishing_iff,and_false,
      div_one,zero_mul,zero_sub] using! ((spin_zero t).mul_const (a.val e.val.1)).sub_const (a.val e.val.2)
  · obtain ⟨n,m,k⟩ := good.value e.val.1
    refine ⟨_,n,m,k,fun t => ?_⟩
    simpa only [rotate,swivel_val,i,l,ite_true,ite_false,vanishing_iff,false_and,
      div_one,zero_mul,sub_zero] using! (tendsto_const_nhds (x := a.val e.val.1)).sub
      ((spin_zero t).mul_const (a.val e.val.2))
  exact ⟨_,nz,u,w,fun t => by simp [rotate,swivel_val,i,l,vanishing_iff]⟩

theorem direction (good : Good V a) :
    Direction towards V (fun j t => normalize hn (rotate h (radius j) t) unit) (vanishing A) := by
  refine ⟨fun j => spin (radius j),fun j => spin_ne _,spin_zero,?_⟩
  rintro (_|(_|e))
  · exact ⟨1,one_ne_zero,V.one_mem,by simp,fun _ => by simp [form,vanishing,diff]⟩
  · refine ⟨1,one_ne_zero,V.one_mem,by simp,fun t => ?_⟩
    have ne : some none ∉ vanishing A := by simp [vanishing,diff]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => by
      simp only [ne,ite_false,div_one]
      exact (shift_sum hn _ _).symm)
  obtain ⟨c,n,u,w,t⟩ := lead_edge h e good
  refine ⟨c,n,u,w,fun q => ?_⟩
  exact (t q).congr' (Eventually.of_forall fun j =>
    congrArg (· / _) (shift_diff (rotate h _ _) unit.val _ _).symm)

def normalizedTurn : Path (normalize hn a unit) (normalize hn a unit) :=
  (turn h).map (continuous_normalize hn continuous_id continuous_const)

theorem spin_shrinks (good : Good V a) :
    Shrinks V (vanishing A) (normalizedTurn hn h) := by
  exact contract (fun r t => normalize hn (rotate h r t) unit)
    (continuous_normalize hn (continuous_rotate h) continuous_const)
    (fun r => by rw [rotate_closed])
    (fun t => by rw [rotate_initial]; rfl) (direction hn h good)

theorem Bounds.rotate {T : Reading (Colored H) Q} (B : Bounds V H m T) (good : Good V a) :
    walk (T.pull (slice H hn)) ((turn h).map (Intermediate.continuous_mark H)) ^ m = 1 :=
  B.twist (normalizedTurn hn h) (spin_shrinks hn h good)

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
