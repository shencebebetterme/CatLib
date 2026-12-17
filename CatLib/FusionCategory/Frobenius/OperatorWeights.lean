/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:23:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OperatorFamily

/-! # Splitting when the operators differ by scalars on invariant subspaces -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S T : Set (Module.End ℂ V)} {U W : Submodule ℂ V}

theorem Preserved.sup (hU : Preserved T U) (hW : Preserved T W)
    (bij : ∀ f ∈ T, Function.Bijective f) : Preserved T (U ⊔ W) := by
  intro f hf x
  obtain ⟨inj,onto⟩ := bij f hf
  constructor
  · intro hx
    obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u,rfl⟩ := onto u
    obtain ⟨w,rfl⟩ := onto w
    exact Submodule.mem_sup.mpr ⟨u,(hU f hf _).mp hu,w,(hW f hf _).mp hw,
      inj ((map_add f u w).trans e)⟩
  · intro hx
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨_,(hU f hf u).mpr hu,_,(hW f hf w).mpr hw,(map_add f u w).symm⟩

def Scales (S T : Set (Module.End ℂ V)) (U : Submodule ℂ V) : Prop :=
  ∀ f ∈ S, ∃ g ∈ T, ∃ a : ℂ, a ≠ 0 ∧ ∀ x ∈ U, f x = a • g x

theorem Scales.inf (h : Scales S T U) (hu : Preserved S U)
    (hw : Preserved T W) : Preserved S (W ⊓ U) := by
  intro f hf x
  obtain ⟨g,hg,a,ha,eq⟩ := h f hf
  change f x ∈ W ∧ f x ∈ U ↔ x ∈ W ∧ x ∈ U
  rw [hu _ hf]
  by_cases hx : x ∈ U
  · rw [eq x hx,Submodule.smul_mem_iff _ ha,hw _ hg]
  · simp only [hx,and_false]

/-- On each subspace the rescaling factors may depend on the operator.
The covering subspaces need only span the whole representation. -/
theorem SplitFamily.of_weights [FiniteDimensional ℂ V]
    (h : SplitFamily T) (bij : ∀ f ∈ S, Function.Bijective f)
    (cover : ∀ M : Submodule ℂ V,
      (∀ P, Preserved S P → Preserved T P → Scales S T P → Scales T S P → P ≤ M) → M = ⊤) :
    SplitFamily S := by
  intro U hu
  let cand : Set (Submodule ℂ V) := {W | Preserved S W ∧ Disjoint U W}
  have bot : (⊥ : Submodule ℂ V) ∈ cand := by
    refine ⟨fun f hf x => ?_,disjoint_bot_right⟩
    rw [Submodule.mem_bot,Submodule.mem_bot]
    exact (map_eq_zero_iff f (bij _ hf).1)
  obtain ⟨W,⟨hw,dis⟩,maximal⟩ := wellFounded_gt.has_min cand ⟨⊥,bot⟩
  refine ⟨W,hw,dis,codisjoint_iff.mpr (cover (U ⊔ W) ?_)⟩
  intro P hp hp' st ts
  obtain ⟨L,hl,hc⟩ := h _ (ts.inf hp' (hu.sup hw bij))
  have hd : Disjoint (U ⊔ W) (L ⊓ P) := by
    rw [disjoint_iff,inf_comm L,← inf_assoc,hc.inf_eq_bot]
  have he : W ⊔ (L ⊓ P) ∈ cand :=
    ⟨hw.sup (st.inf hp hl) bij,dis.disjoint_sup_right_of_disjoint_sup_left hd⟩
  have le : W ⊔ (L ⊓ P) ≤ W := (le_sup_left.eq_or_lt.resolve_right (maximal _ he)).ge
  intro x hx
  have top : x ∈ ((U ⊔ W) ⊓ P) ⊔ L := by rw [hc.sup_eq_top]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp top
  have hz' : z ∈ P := by
    simpa only [add_sub_cancel_left] using P.sub_mem hx hy.2
  exact Submodule.add_mem _ hy.1 (Submodule.mem_sup_right
    (le (Submodule.mem_sup_right (show z ∈ L ⊓ P from ⟨hz,hz'⟩))))

end CatLib.Frobenius.Boundary
