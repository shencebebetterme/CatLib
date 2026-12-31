/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:39:14 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.LocalPentagonWeights
public import CatLib.FusionCategory.Frobenius.SharedWeightTransfer

/-! # The local pentagon equations as one table

The first rows contain the corner equations. The remaining rows impose
the starting condition on restrictions and the coboundary identity on
both generators. All rows share a single scalar functional.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open groupCohomology Sphere Hodge Hodge.Weighted
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (Ordered r 4) V} {ρ : Representation ℂ (Ordered r 5) V}
  {μ ν : Hodge.Weighted.Weights (Ordered r 4)}

open External


namespace Table

local instance : Fintype Side := Fintype.ofFinite _

abbrev Index := Side ⊕ Direction
abbrev Output (V : Type) := Index → V × V × V

def target (ρ : Representation ℂ (Ordered r 5) V) (b : Ordered r 5 → V)
    (z : V) : Output V
  | .inl f => (b (x r f),b (y r f),0)
  | .inr i => (b (route r i (Four.zero r)),diff ρ z (route r i (Four.zero r)),
      diff ρ z (route r i (Four.one r)))

def column (ρ : Representation ℂ (Ordered r 5) V) (b : Ordered r 5 → V)
    (z : V) (g : Ordered r 4) : Output V
  | .inl f => (0,0,b (side r f g) - b (side r f (Four.turnPair r g)))
  | .inr i =>
    let τ := ρ.comp (route r i)
    (diff τ (b (route r i g)) (Four.zero r),diff τ (diff τ z g) (Four.zero r),
      diff τ (diff τ z g) (Four.one r))

def auxiliary (ρ : Representation ℂ (Ordered r 5) V) (u : Flag → V) : Output V
  | .inl f => (diff ρ (u (Weighted.first f)) (x r f),diff ρ (u (last f)) (y r f),
      u (last f) - u (Weighted.first f))
  | .inr _ => 0

theorem diff_lift (μ : Hodge.Weighted.Weights (Ordered r 4))
    (σ : Representation ℂ (Ordered r 4) V) (a : Ordered r 4 → V) (g : Ordered r 4) :
    lift μ (fun h => diff σ (a h) g) = diff σ (lift μ a) g := by
  unfold diff
  rw [lift_sub,lift_map]

theorem edge {b : cocycles₁ (Rep.of ρ)} {z : V} {u : Flag → V} :
    (∀ f : Side, target ρ b z (.inl f) =
      lift μ (fun g => column ρ b z g (.inl f)) + auxiliary ρ u (.inl f)) ↔
      Corners μ ρ b u := by
  apply forall_congr'
  intro f
  simp only [target,column,auxiliary,Sample.lift_prod,show (fun _ : Ordered r 4 => (0:V)) = 0
    from rfl,map_zero,lift_sub,Prod.mk_add_mk,zero_add,Prod.mk.injEq]
  refine and_congr eq_comm (and_congr eq_comm ?_)
  constructor <;> intro h
  · rw [← sub_eq_zero] at h
    apply sub_eq_zero.mp
    convert h using 1
    abel
  rw [← h]
  abel

theorem local_test {b : cocycles₁ (Rep.of ρ)} {z : V} {u : Flag → V} {i : Direction} :
    target ρ b z (.inr i) = lift μ (fun g => column ρ b z g (.inr i)) +
        auxiliary ρ u (.inr i) ↔
      diff ρ (lift μ (fun g => b (route r i g))) (route r i (Four.zero r)) =
        b (route r i (Four.zero r)) ∧
      ∀ j, let τ := ρ.comp (route r i)
           diff τ (lift μ (diff τ z)) (endpoint r j) = diff τ z (endpoint r j) := by
  simp only [target,column,auxiliary,Sample.lift_prod,diff_lift,add_zero,Prod.mk.injEq]
  refine and_congr eq_comm ⟨fun h j => ?_,fun h => ⟨(h false).symm,(h true).symm⟩⟩
  cases j
  · exact h.1.symm
  exact h.2.symm

theorem iff_conditions :
    (∀ (b : cocycles₁ (Rep.of ρ)) (z : V), ∃ u,
      target ρ b z = lift μ (column ρ b z) + auxiliary ρ u) ↔ FaceConditions μ ρ := by
  simp only [Sample.lift_pi,funext_iff,Pi.add_apply,Sum.forall,edge,local_test]
  constructor
  · intro h
    refine ⟨fun b i => ((h b 0).choose_spec.2 i).1,fun z i => ((h 0 z).choose_spec.2 i).2,
      fun b => ⟨_,(h b 0).choose_spec.1⟩⟩
  intro h b z
  obtain ⟨u,v⟩ := h.corners b
  exact ⟨u,v,fun i => ⟨h.start b i,h.solve z i⟩⟩

end Table

end CatLib.Frobenius.Growth.Torus
