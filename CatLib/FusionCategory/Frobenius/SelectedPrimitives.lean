/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:57:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwistedLiftSpan

/-! # Normalized endpoint primitives and their naturality -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    {σ τ : Representation ℂ (Ordered r 4) V}

/-- Use the unique primitive in the span of the given cocycle.
This removes the ambiguity by global flat sections. -/
structure Selected (S : FourForms V r) (s : σ.IsSemisimpleRepresentation)
    (b : cocycles₁ (Rep.of σ)) (i : Bool) (v : V) : Prop where
  mem : v ∈ support b
  loop : ∀ g, (S.form σ s).path i i g b = b g - diff σ v g

theorem select (S : FourForms V r) (s : σ.IsSemisimpleRepresentation)
    (b : cocycles₁ (Rep.of σ)) (i : Bool) : ∃ v, Selected S s b i v := by
  obtain ⟨w,h⟩ := (S.form _ s).represents i b
  have m (g) : σ g w - w ∈ support b := by
    rw [← sub_sub_cancel (b g) (σ g w - w),← h g]
    exact (support b).toSubmodule.sub_mem (mem_support b g) (path_mem S s b i i g)
  obtain ⟨u,v,f⟩ := Constituent.fixedLift_of_semisimple s (support b) w m
  refine ⟨w-u,⟨?_,fun g => ?_⟩⟩
  · rw [← neg_sub]; exact (support b).toSubmodule.neg_mem v
  rw [h,diff,map_sub,f,sub_sub_sub_cancel_right]

namespace Selected

variable {S : FourForms V r} {s : σ.IsSemisimpleRepresentation}
    {t : τ.IsSemisimpleRepresentation} {b : cocycles₁ (Rep.of σ)}
    {c : cocycles₁ (Rep.of τ)} {v w : V}

theorem transport (m : Selected S s b false v) (e : Bool → Bool)
    (f : Ordered r 4 →* Ordered r 4) (onto : Function.Surjective f)
    (L : Module.End ℂ V) (lin : ∀ g x, L (σ (f g) x) = τ g (L x))
    (pres : Preserves (S.form σ s).toIntegral (S.form τ t).toIntegral e f L)
    (a : ∀ g, L (b (f g)) = c g) (i : Bool) (o : e i = false) :
    Selected S t c i (L v) := by
  have le : (support b).toSubmodule ≤ (support c).toSubmodule.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨j,rfl⟩ := onto g
    change L (b (f j)) ∈ support c
    rw [a]
    exact mem_support c _
  refine ⟨le m.mem,fun g => ?_⟩
  have h := pres b c ⟨0,fun h => by rw [a,sub_self,map_zero,sub_self]⟩ i i g
  rw [o,m.loop,diff,map_sub,map_sub,lin,a] at h
  exact h.symm

theorem same (m : Selected S s b false v) (t : τ.IsSemisimpleRepresentation)
    (L : Module.End ℂ V) (lin : ∀ g x, L (σ g x) = τ g (L x))
    (a : ∀ g, L (b g) = c g) : Selected S t c false (L v) :=
  m.transport id (MonoidHom.id _) Function.surjective_id L lin (S.flat _ _ s t L lin) a false rfl

theorem other (m : Selected S s b false v) (t : τ.IsSemisimpleRepresentation)
    (L : Module.End ℂ V) (lin : ∀ g x, L (σ (Four.turnPair r g) x) = τ g (L x))
    (a : ∀ g, L (b (Four.turnPair r g)) = c g) : Selected S t c true (L v) :=
  m.transport Bool.not _ (Four.turnPair_surjective r) L lin (S.swap _ _ s t L lin) a true rfl

theorem start (m : Selected S s b false v) : diff σ v (Four.zero r) = b (Four.zero r) :=
  (sub_eq_zero.mp ((m.loop _).symm.trans ((S.form σ s).start b))).symm

theorem exact_loop {i : Bool} (m : Selected S s b i v) (h : H1π (Rep.of σ) b = 0) :
    diff σ v = b.val :=
  funext fun g => (sub_eq_zero.mp ((m.loop g).symm.trans
    ((S.form σ s).exact_zero b h i i g))).symm

theorem gap (hr : 0 < r) (m : Selected S s b false v) (n : Selected S s b true w) :
    v-w = (S.form σ s).value b := by
  let d := (S.form σ s).value b
  have mem : d ∈ support b := path_mem S s b false true 1
  apply sub_eq_zero.mp
  apply fixed_zero hr s ((support b).toSubmodule.sub_mem
    ((support b).toSubmodule.sub_mem m.mem n.mem) mem)
  intro g
  have e := (S.form σ s).loop_relation false true g b
  rw [m.loop,n.loop,diff,diff] at e
  change σ g d + (b g - (σ g v - v)) = b g - (σ g w - w) + d at e
  change σ g (v-w-d) = v-w-d
  rw [map_sub,map_sub]
  linear_combination (norm := abel) -e

end Selected

end CatLib.Frobenius.Hodge.Weighted
