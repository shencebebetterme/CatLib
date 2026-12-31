/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:56:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonSums

/-! # The span of a four-point cocycle has no fixed vectors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    {σ τ : Representation ℂ (Ordered r 4) V}

open Constituent

def support (b : cocycles₁ (Rep.of σ)) : Subrepresentation σ where
  toSubmodule := Submodule.span ℂ (Set.range b.val)
  apply_mem_toSubmodule g := by
    let U := Submodule.span ℂ (Set.range b.val)
    have h (k) : b k ∈ U := Submodule.subset_span (Set.mem_range_self k)
    suffices U ≤ U.comap (σ g) from fun _ t => this t
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    have e : b (g*k) = σ g (b k) + b g := (mem_cocycles₁_iff b).mp b.2 g k
    exact show σ g (b k) ∈ U from (eq_sub_of_add_eq e.symm).symm ▸ U.sub_mem (h _) (h _)

theorem mem_support (b : cocycles₁ (Rep.of σ)) (g : Ordered r 4) :
    b g ∈ support b := Submodule.subset_span (Set.mem_range_self g)

theorem kills (b : cocycles₁ (Rep.of σ)) (L : Module.End ℂ V)
    (e : ∀ g, L (b g) = 0) {v} (m : v ∈ support b) : L v = 0 :=
  (show (support b).toSubmodule ≤ L.ker from Submodule.span_le.mpr
    (by rintro _ ⟨g,rfl⟩; exact e g)) m

theorem torsion_kills (hr : 0 < r) (b : cocycles₁ (Rep.of σ))
    (L : Module.End ℂ V) (lin : ∀ g x, L (σ g x) = L x) (g : Ordered r 4) :
    L (b g) = 0 := by
  have gen (a) (p : a ^ r = 1) : L (b a) = 0 := by
    rw [← primitive_eq b hr p,map_sub,lin,sub_self]
  have h : g ∈ Subgroup.closure (insert (Four.zero r) (insert (Four.one r) ∅)) := by
    rw [Four.generate]; trivial
  induction h using Subgroup.closure_induction with
  | mem a m =>
    rcases m with rfl|rfl|e
    · exact gen _ (Four.pair_period r _)
    · exact gen _ (Four.pair_period r _)
    exact e.elim
  | one => rw [cocycles₁_map_one,map_zero]
  | mul g f _ _ i j =>
    rw [(mem_cocycles₁_iff b).mp b.2,map_add,lin,j,i,zero_add]
  | inv g _ i =>
    rw [← lin g,cocycles₁_map_inv b g,map_neg,i,neg_zero]

theorem fixed_zero (hr : 0 < r) (s : σ.IsSemisimpleRepresentation)
    {b : cocycles₁ (Rep.of σ)} {v} (m : v ∈ support b) (f : ∀ g, σ g v = v) : v = 0 := by
  let U : Subrepresentation σ :=
    { toSubmodule := σ.invariants
      apply_mem_toSubmodule := fun g {x} h => by rw [h g]; exact h }
  obtain ⟨q,i,e⟩ := split s U
  let P := U.toSubmodule.subtype.comp q
  have eq (g x) : P (σ g x) = P x := by
    change (q _).val = _
    rw [e]
    exact (show ∀ h, σ h (q x) = (q x : V) from (q x).property) g
  exact (congrArg Subtype.val (i ⟨v,f⟩)).symm.trans (kills b P (torsion_kills hr b P eq) m)

theorem path_mem (S : FourForms V r) (s : σ.IsSemisimpleRepresentation)
    (b : cocycles₁ (Rep.of σ)) (i j : Bool) (g : Ordered r 4) :
    (S.form _ s).path i j g b ∈ support b := by
  obtain ⟨q,f,lin⟩ := split s (support b)
  let P := (support b).toSubmodule.subtype.comp q
  have e := S.flat _ _ s s P (fun g x => congrArg Subtype.val (lin g x)) b b
    ⟨0,fun a => by
      have t : P (b a) = b a := congrArg Subtype.val (f ⟨_,mem_support b a⟩)
      change P (b a) - b a = σ a 0 - 0
      rw [t,sub_self,map_zero,sub_zero]⟩ i j g
  exact e ▸ (show P ((S.form _ s).path i j g b) ∈ support b from (q _).property)

end CatLib.Frobenius.Hodge.Weighted
