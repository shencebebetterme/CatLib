/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:05:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MinimalCocycleSpan

/-! # A linear word-length bound for a four-point cocycle -/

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

namespace Words

def stage (b : cocycles₁ (Rep.of σ)) (k : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ l : List (Ordered r 4), l.length ≤ k ∧
    (∀ g ∈ l, g ∈ ({Four.zero r,Four.one r} : Set _)) ∧ v = b l.prod}

theorem mono (b : cocycles₁ (Rep.of σ)) : Monotone (stage b) := by
  intro k m h
  apply Submodule.span_mono
  rintro _ ⟨l,n,s,rfl⟩
  exact ⟨l,n.trans h,s,rfl⟩

theorem le (b : cocycles₁ (Rep.of σ)) (k : ℕ) :
    stage b k ≤ (support b).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,_,_,rfl⟩
  exact mem_support b _

theorem step (b : cocycles₁ (Rep.of σ)) {k : ℕ} {g}
    (p : g ∈ ({Four.zero r,Four.one r} : Set (Ordered r 4))) :
    b g ∈ stage b (k+1) ∧ ∀ v ∈ stage b k, σ g v ∈ stage b (k+1) := by
  have h : b g ∈ stage b (k+1) := Submodule.subset_span ⟨[g],by simp,by simpa,by rw [List.prod_singleton]⟩
  refine ⟨h,?_⟩
  change stage b k ≤ (stage b (k+1)).comap (σ g)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,n,t,rfl⟩
  have e : b (g*l.prod) = σ g (b l.prod) + b g := (mem_cocycles₁_iff b).mp b.2 _ _
  change σ g (b l.prod) ∈ stage b (k+1)
  rw [eq_sub_of_add_eq e.symm]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨g::l,by simpa,by simpa using And.intro p t,
    by rw [List.prod_cons]⟩) h

variable [FiniteDimensional ℂ V] {k : ℕ}

theorem plateau (h : stage b k = stage b (k+1)) :
    stage b k = (support b).toSubmodule := by
  refine le_antisymm (le _ _) (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,rfl⟩
  let U := stage b k
  suffices ∀ g : Ordered r 4, b g ∈ U ∧ ∀ x ∈ U, σ g x ∈ U from (this a).1
  intro g
  have gen : g ∈ Subgroup.closure ({Four.zero r,Four.one r} : Set _) := by
    rw [show ({Four.one r} : Set _) = insert (Four.one r) ∅ by ext; simp]
    rw [Four.generate r]; trivial
  induction gen using Subgroup.closure_induction with
  | mem g m =>
    have q := step b (k := k) m
    rw [← h] at q
    exact q
  | one => simp [cocycles₁_map_one]
  | mul g f _ _ e l =>
    refine ⟨?_,fun x hx => ?_⟩
    · rw [(mem_cocycles₁_iff b).mp b.2]
      exact U.add_mem (e.2 _ l.1) e.1
    rw [map_mul,Module.End.mul_apply]
    exact e.2 _ (l.2 _ hx)
  | inv g _ t =>
    have inv (x) (hx : x ∈ U) : σ g⁻¹ x ∈ U := by
      let f := (σ g).restrict (fun v hv => t.2 v hv)
      have inj : Function.Injective f := fun x y e => Subtype.ext (by
        have eq : σ g x.val = σ g y.val := congrArg Subtype.val e
        simpa only [Representation.inv_self_apply] using congrArg (σ g⁻¹) eq)
      obtain ⟨y,eq⟩ := LinearMap.surjective_of_injective inj ⟨x,hx⟩
      have w : σ g y.val = x := congrArg Subtype.val eq
      rw [← w,Representation.inv_self_apply]
      exact y.2
    refine ⟨?_,inv⟩
    have e := cocycles₁_map_inv b g
    have q : σ g (b g⁻¹) = -b g := e
    have v := inv _ (q.symm ▸ U.neg_mem t.1)
    rwa [Representation.inv_self_apply σ] at v

theorem full (b : cocycles₁ (Rep.of σ)) (bound : finrank ℂ (support b).toSubmodule ≤ k) :
    stage b k = (support b).toSubmodule := by
  suffices ∃ i ≤ k, stage b i = stage b (i+1) by
    obtain ⟨i,n,e⟩ := this
    exact le_antisymm (le _ _) ((plateau e) ▸ mono b n)
  by_contra! bad
  have grow (j) (hj : j ≤ k+1) : j ≤ finrank ℂ (stage b j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (mono b (Nat.le_succ j)) (bad j (by omega)))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt lt)
  exact Nat.not_succ_le_self k ((grow _ le_rfl).trans ((Submodule.finrank_mono (le b _)).trans bound))

end Words

end CatLib.Frobenius.Hodge.Weighted
