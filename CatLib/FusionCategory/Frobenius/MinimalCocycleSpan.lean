/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:04:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntrinsicPentagon

/-! # The smallest affine subspace associated to a four-point cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Ordered r 4) V} {τ : Representation ℂ (Ordered r 4) W}
    {b : cocycles₁ (Rep.of σ)}

theorem Core.smallest {v : V} (h : Core b v) {w} (m : w ∈ support b) :
    support (shift b v) ≤ support (shift b w) := by
  let U := support (shift b w)
  have u : v - w ∈ U := h w m
  have e : shift b v = shift (shift b w) (v-w) := by
    apply Subtype.ext
    funext g
    change shift b v g = shift (shift b w) (v-w) g
    rw [shift_apply,shift_apply,shift_apply,map_sub]
    abel
  rw [e]
  exact shift_le u

theorem Core.add {v u : V} (h : Core b v) (m : u ∈ support (shift b v)) :
    Core b (v+u) := by
  intro w e
  rw [add_sub_right_comm]
  exact (support (shift b w)).toSubmodule.add_mem (h w e) (h.smallest e m)

theorem Core.translate {v : V} (h : Core b v) (w : V) :
    Core b w ↔ w-v ∈ support (shift b v) :=
  ⟨fun t => t v h.mem,fun m => by simpa using h.add m⟩

theorem core_of_le (hr : 0 < r) (s : σ.IsSemisimpleRepresentation)
    {v} (mv : v ∈ support b)
    (h : ∀ w ∈ support b, support (shift b v) ≤ support (shift b w)) :
    Core b v := by
  intro w mw
  let U := support (shift b w)
  have k (g) : σ g (v-w) - (v-w) ∈ U := by
    have eq : σ g (v-w) - (v-w) = shift b w g - shift b v g := by
      rw [map_sub,shift_apply,shift_apply]; abel
    rw [eq]
    exact U.toSubmodule.sub_mem (mem_support _ g) (h w mw (mem_support _ g))
  obtain ⟨x,m,f⟩ := Constituent.fixedLift_of_semisimple s U _ k
  have a : x ∈ support b := by
    have e := (support b).toSubmodule.add_mem (shift_le mw m)
      ((support b).toSubmodule.sub_mem mv mw)
    rwa [sub_add_cancel] at e
  rw [fixed_zero hr s a f,zero_sub] at m
  exact U.toSubmodule.neg_mem_iff.mp m

theorem Selected.core (hr : 0 < r) {S : FourForms V r}
    {s : σ.IsSemisimpleRepresentation} {i v} (h : Selected S s b i v) :
    Core b v := by
  apply core_of_le hr s h.mem
  intro w _
  change Submodule.span ℂ _ ≤ (support (shift b w)).toSubmodule
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have e := S.flat σ σ s s LinearMap.id (fun _ _ => rfl) b (shift b w)
    ⟨w,fun a => by
      change b a - shift b w a = σ a w - w
      rw [shift_apply,sub_sub_cancel]⟩ i i g
  have eq : shift b v g = (S.form _ s).path i i g (shift b w) :=
    (h.loop g).symm.trans e
  change shift b v g ∈ support (shift b w)
  rw [eq]
  exact path_mem S s (shift b w) i i g

variable [FiniteDimensional ℂ V]

theorem core_exists (hr : 0 < r) (s : σ.IsSemisimpleRepresentation)
    (b : cocycles₁ (Rep.of σ)) :
    ∃ v, Core b v ∧ diff σ v (Four.zero r) = b (Four.zero r) := by
  obtain ⟨S⟩ := fourForms_nonempty hr V
  obtain ⟨v,t⟩ := select S s b false
  exact ⟨v,t.core hr,t.start⟩

theorem core_iff_minimum (hr : 0 < r) (s : σ.IsSemisimpleRepresentation) {v} :
    Core b v ↔ v ∈ support b ∧
      ∀ w ∈ support b, finrank ℂ (support (shift b v)).toSubmodule ≤
        finrank ℂ (support (shift b w)).toSubmodule := by
  refine ⟨fun h => ⟨h.mem,fun w m => Submodule.finrank_mono (h.smallest m)⟩,?_⟩
  rintro ⟨m,p⟩
  obtain ⟨u,h,_⟩ := core_exists hr s b
  have a := Submodule.eq_of_le_of_finrank_le
    (show (support (shift b u)).toSubmodule ≤ (support (shift b v)).toSubmodule from
      h.smallest m) (p u h.mem)
  apply core_of_le hr s m
  intro w e
  change (support (shift b v)).toSubmodule ≤ _
  rw [← a]
  exact h.smallest e

end CatLib.Frobenius.Hodge.Weighted
