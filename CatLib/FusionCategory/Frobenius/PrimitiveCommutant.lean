/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:10:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortCocycleWords

/-! # Testing normalized primitives on the two generators -/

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

def Intertwines (σ : Representation ℂ (Ordered r 4) V) (L : Module.End ℂ V) : Prop :=
  (∀ x, L (σ (Four.zero r) x) = σ (Four.zero r) (L x)) ∧
  (∀ x, L (σ (Four.one r) x) = σ (Four.one r) (L x))

def Sends (b : cocycles₁ (Rep.of σ)) (L : Module.End ℂ V) (z : V) : Prop :=
  L (b (Four.zero r)) = diff σ z (Four.zero r) ∧
  L (b (Four.one r)) = diff σ z (Four.one r)

/-- The variables (L,z) below belong to the kernel of a fixed linear map.
One can therefore test the equations on a basis. -/
def Respects (b : cocycles₁ (Rep.of σ)) (v : V) : Prop :=
  ∀ L : Module.End ℂ V, Intertwines σ L → ∀ z, Sends b L z → Sends b L (L v)

variable {L : Module.End ℂ V} {z v : V}

theorem Intertwines.all (a : Intertwines σ L) : ∀ g x, L (σ g x) = σ g (L x) :=
  Four.by_endpoints L a.1 a.2

theorem Sends.all (h : Sends b L z) (a : Intertwines σ L) (g : Ordered r 4) :
    L (b g) = diff σ z g := by
  let c := coboundary σ z
  change L (b g) = c g
  have m : g ∈ Subgroup.closure (insert (Four.zero r) (insert (Four.one r) ∅)) := by
    rw [Four.generate]; trivial
  induction m using Subgroup.closure_induction with
  | mem _ e =>
    rcases e with rfl|rfl|i
    · exact h.1
    · exact h.2
    exact i.elim
  | one => rw [cocycles₁_map_one,cocycles₁_map_one,map_zero]
  | mul g f _ _ j k =>
    rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff c).mp c.2,map_add,a.all,j,k]
  | inv g _ j =>
    apply (show Function.Injective (σ g) from fun x y e => by
      simpa only [Representation.inv_self_apply] using congrArg (σ g⁻¹) e)
    rw [← a.all,cocycles₁_map_inv b g,cocycles₁_map_inv c g,map_neg,j]

variable [FiniteDimensional ℂ V]

theorem Core.respects (hr : 0 < r) (s : σ.IsSemisimpleRepresentation) (m : Core b v) :
    Respects b v := by
  intro L a z h
  obtain ⟨S⟩ := fourForms_nonempty hr V
  obtain ⟨w,t⟩ := select S s b false
  have f := (t.same (c := coboundary σ z) s L a.all (h.all a)).exact_loop
    ((H1π_eq_zero_iff _).mpr ⟨z,rfl⟩)
  change diff σ (L w) = diff σ z at f
  have e : L v = L w := Core.keep (m _ t.mem) L fun g => by
    rw [h.all a,← f,diff,diff,map_sub,a.all]
  rw [e]
  unfold Sends
  rw [f]
  exact h

omit [FiniteDimensional ℂ V] in
theorem Respects.smaller (s : σ.IsSemisimpleRepresentation) (m : Respects b v) (w : V) :
    support (shift b v) ≤ support (shift b w) := by
  let U := support (shift b w)
  obtain ⟨q,i,e⟩ := Constituent.split s U
  let P := U.toSubmodule.subtype.comp q
  let L := LinearMap.id - P
  have lin (g x) : L (σ g x) = σ g (L x) := by
    change σ g x - P (σ g x) = σ g (x-P x)
    rw [map_sub,show P (σ g x) = σ g (P x) from congrArg Subtype.val (e g x)]
  have u (x) : L x = 0 ↔ x ∈ U := by
    change x - P x = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨fun k => k.symm ▸ (q x).property,fun k => (congrArg Subtype.val (i ⟨x,k⟩)).symm⟩
  have solve (x : V) (g) : shift b x g ∈ U ↔ L (b g) = diff σ (L x) g := by
    rw [← u,shift_apply,map_sub,map_sub,lin,sub_eq_zero]
    rfl
  have a : Intertwines σ L := ⟨lin _,lin _⟩
  have h := m L a (L w) ⟨(solve _ _).mp (mem_support _ _),(solve _ _).mp (mem_support _ _)⟩
  change Submodule.span ℂ _ ≤ U.toSubmodule
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact (solve _ _).mpr (h.all a _)

theorem core_iff_respects (hr : 0 < r) (s : σ.IsSemisimpleRepresentation) :
    Core b v ↔ v ∈ support b ∧ Respects b v :=
  ⟨fun h => ⟨h.mem,h.respects hr s⟩,fun ⟨m,e⟩ =>
    core_of_le hr s m fun w _ => e.smaller s w⟩

theorem word_test (hr : 0 < r) (s : σ.IsSemisimpleRepresentation)
    {k : ℕ} (bound : finrank ℂ (support b).toSubmodule ≤ k) :
    Core b v ↔ v ∈ Words.stage b k ∧ Respects b v := by
  rw [Words.full b bound]
  exact core_iff_respects hr s

end CatLib.Frobenius.Hodge.Weighted
