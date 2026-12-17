/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:18:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OperatorFamily

/-! # Restrict a family of invertible operators to an invariant subspace -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {S : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)}

theorem SplitFamily.subspace (h : SplitFamily T) (i : V →ₗ[ℂ] W)
    (hi : Function.Injective i)
    (lift : ∀ f ∈ S, ∃ g ∈ T, ∀ x, i (f x) = g (i x))
    (rest : ∀ g ∈ T, ∃ f ∈ S, ∀ x, i (f x) = g (i x))
    (onto : ∀ f ∈ S, Function.Surjective f)
    (inj : ∀ g ∈ T, Function.Injective g) : SplitFamily S := by
  intro U hU
  have stable : Preserved T (U.map i) := by
    intro g hg y
    obtain ⟨f,hf,he⟩ := rest g hg
    constructor
    · rintro ⟨v,hv,eq⟩
      obtain ⟨x,rfl⟩ := onto f hf v
      rw [he] at eq
      exact ⟨x,(hU f hf _).mp hv,inj g hg eq⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,(hU f hf _).mpr hx,he x⟩
  obtain ⟨W',hW,hc⟩ := h (U.map i) stable
  refine ⟨W'.comap i,?_,?_⟩
  · intro f hf x
    obtain ⟨g,hg,eq⟩ := lift f hf
    change i (f x) ∈ W' ↔ i x ∈ W'
    rw [eq,hW g hg]
  constructor
  · rw [disjoint_iff]
    apply bot_unique
    intro v hv
    have hz : i v ∈ U.map i ⊓ W' := ⟨⟨v,hv.1,rfl⟩,hv.2⟩
    rw [hc.inf_eq_bot] at hz
    exact hi ((Submodule.mem_bot ℂ).mp hz |>.trans (map_zero i).symm)
  · rw [codisjoint_iff]
    apply top_unique
    intro v _
    have hx : i v ∈ U.map i ⊔ W' := by rw [hc.sup_eq_top]; trivial
    obtain ⟨_,⟨u,hu,rfl⟩,x,hx,e⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨u,hu,v-u,show i (v-u) ∈ W' by
      rw [map_sub,← e,add_sub_cancel_left]; exact hx,add_sub_cancel _ _⟩

end CatLib.Frobenius.Boundary
