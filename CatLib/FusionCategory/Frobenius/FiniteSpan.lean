/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:19:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuotientTests
public import CatLib.FusionCategory.Frobenius.AdicFunctor

/-! # A finite quotient detects a nonzero cohomology class

Take independent samples of the pairs (action minus identity, cocycle).
Their determinant in dual coordinates remains nonzero after sufficiently
small perturbations. Any primitive on a subgroup meeting all the prescribed
cosets then gives a primitive on the entire group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Filter Topology

variable {Q V K I : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q]
  [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup Q]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K} {f : Q → V}

theorem independent_mod [Fintype I] (c : PlaceContinuous κ f)
    {x : I → Q} (ind : LinearIndependent ℂ (f ∘ x)) :
    ∃ N : OpenNormalSubgroup Q, ∀ y : I → Q, (∀ i, (x i)⁻¹ * y i ∈ N) →
      LinearIndependent ℂ (f ∘ y) := by
  classical
  have : Nonempty (OpenNormalSubgroup Q) := ⟨⟨⟨⊤,isOpen_univ⟩,inferInstance⟩⟩
  let b := Basis.span ind
  obtain ⟨g,ext⟩ := b.equivFun.toLinearMap.exists_extend
  let D (y : I → Q) := Matrix.of fun i j => g (f (y i)) j
  have e : D x = 1 := by
    ext i j
    have k : g (f (x i)) = b.equivFun (b i) := by
      have u := LinearMap.congr_fun ext (b i)
      rw [LinearMap.comp_apply,Submodule.subtype_apply] at u
      rw [show (b i).val = f (x i) by rw [show b = Basis.span ind from rfl,Basis.span_apply]; rfl] at u
      exact u
    simp only [D,Matrix.of_apply,k,Basis.equivFun_self,Matrix.one_apply]
  have cont : Continuous fun y => κ (D y).det := by
    simp only [RingHom.map_det]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (c ((LinearMap.proj j).comp g)).comp (continuous_apply i)
  by_contra! bad
  choose y m z using bad
  have van (N) : (D (y N)).det = 0 := by
    by_contra k
    exact z N (LinearIndependent.of_comp g (Matrix.linearIndependent_rows_of_det_ne_zero k))
  have t : Tendsto y atBot (𝓝 x) := tendsto_pi_nhds.mpr fun i => tendsto_mod fun N => m N i
  have a : κ (D x).det = 0 := (isClosed_eq cont continuous_const).mem_of_tendsto t
    (.of_forall fun N => show κ (D (y N)).det = 0 from (congrArg κ (van N)).trans (map_zero _))
  simp [e] at a

variable [FiniteDimensional ℂ V]

theorem span_mod (c : PlaceContinuous κ f) :
    ∃ N : OpenNormalSubgroup Q, ∀ {G : Type} [Group G] (s : G →* Q), FullMod N s →
      Submodule.span ℂ (Set.range (f ∘ s)) = Submodule.span ℂ (Set.range f) := by
  obtain ⟨I,x,_,a,li⟩ := exists_linearIndependent' ℂ f
  let := li.finite
  let := Fintype.ofFinite I
  obtain ⟨N,k⟩ := independent_mod c li
  refine ⟨N,fun {G} _ s h => ?_⟩
  choose y m using fun i => h (x i)
  have ind := k (s ∘ y) m
  have e : Submodule.span ℂ (Set.range (f ∘ s ∘ y)) = Submodule.span ℂ (Set.range f) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.range_comp_subset_range ..)) ?_
    rw [← a]
    exact (linearIndependent_iff_card_eq_finrank_span.mp ind).symm.trans
      (linearIndependent_iff_card_eq_finrank_span.mp li)
  refine le_antisymm (Submodule.span_mono (Set.range_comp_subset_range ..)) ?_
  rw [← e]
  exact Submodule.span_mono (Set.range_comp_subset_range y (f ∘ s))

theorem adicCocycles.nonzero_mod {α : Representation ℂ Q V} (z : adicCocycles κ α)
    (c : PlaceContinuous κ α) (ne : mkClass κ α z ≠ 0) :
    ∃ N : OpenNormalSubgroup Q, ∀ {G : Type} [Group G] (s : G →* Q), FullMod N s →
      ¬ ∃ v, ∀ g, α (s g) v - v = eval (s g) z := by
  let f (x : Q) := (α x - 1,eval x z)
  have d : PlaceContinuous κ f := by
    have t := (c.sub (.const 1)).map (LinearMap.inl ℂ (End ℂ V) V)
    have u := (adicCocycles.continuous z).map (LinearMap.inr ℂ (End ℂ V) V)
    simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add,f]
      using t.add u
  obtain ⟨N,h⟩ := span_mod d
  refine ⟨N,fun {G} _ s m => ?_⟩
  rintro ⟨v,hv⟩
  let F : End ℂ V × V →ₗ[ℂ] V := (LinearMap.applyₗ v).comp (LinearMap.fst ℂ _ _) -
    LinearMap.snd ℂ _ _
  have a : Submodule.span ℂ (Set.range f) ≤ LinearMap.ker F := by
    rw [← h s m]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact sub_eq_zero.mpr (hv g)
  exact ne ((class_zero z).mpr ⟨v,fun g => sub_eq_zero.mp
    (show F (f g) = 0 from a (Submodule.subset_span (Set.mem_range_self _)))⟩)

end CatLib.Frobenius.External.Companion
