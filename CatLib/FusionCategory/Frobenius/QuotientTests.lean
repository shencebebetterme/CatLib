/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:17:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceReconstruction
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Testing irreducibility and character identities on finite quotients

An irreducible continuous representation stays irreducible upon
restriction to any curve mapping onto a suitable finite quotient.
Conversely the trace rank bound can be checked on curves mapping onto
finer and finer finite quotients. Both facts use the openness of a
nonvanishing determinant in the chosen coefficient topology.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap Matrix Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A G V K I : Type} [Group A] [TopologicalSpace A] [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [NormedField K]
  {κ : ℂ →+* K} {σ : Representation ℂ A V} {f : A → ℂ}

/-- The image meets every coset of the indicated open normal subgroup. -/
def FullMod (N : OpenNormalSubgroup A) (i : G →* A) : Prop :=
  ∀ x : A, ∃ y : G, x⁻¹ * i y ∈ N

theorem FullMod.mono {i : G →* A} {M N : OpenNormalSubgroup A}
    (h : FullMod M i) (le : M ≤ N) : FullMod N i := by
  intro x
  obtain ⟨y,m⟩ := h x
  exact ⟨y,le m⟩

variable [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

theorem tendsto_mod {x : A} {y : OpenNormalSubgroup A → A} (h : ∀ N, x⁻¹ * y N ∈ N) :
    Tendsto y atBot (𝓝 x) := by
  apply tendsto_nhds.mpr
  intro s op hx
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const (y := x) |>.mul continuous_id)) (by simpa)
  filter_upwards [eventually_le_atBot N] with M m
  have z : x * (x⁻¹ * y M) ∈ s := sub (m (h M))
  rwa [mul_inv_cancel_left] at z

theorem trace_det_open [Fintype I] [DecidableEq I] (c : Continuous fun x => κ (f x))
    {x y : I → A} (h : (Matrix.of fun i j => f (x i * y j)).det ≠ 0) :
    ∃ N : OpenNormalSubgroup A, ∀ u v : I → A, (∀ i, (x i)⁻¹ * u i ∈ N) →
      (∀ i, (y i)⁻¹ * v i ∈ N) → (Matrix.of fun i j => f (u i * v j)).det ≠ 0 := by
  have : Nonempty (OpenNormalSubgroup A) := ⟨⟨⟨⊤,isOpen_univ⟩,inferInstance⟩⟩
  by_contra! bad
  choose u v a b e using bad
  let D (z : (I → A) × (I → A)) := (Matrix.of fun i j => f (z.1 i * z.2 j)).det
  have cont : Continuous fun z => κ (D z) := by
    simp only [D,RingHom.map_det]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact c.comp (((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd))
  have t : Tendsto (fun N => (u N,v N)) atBot (𝓝 (x,y)) :=
    (tendsto_pi_nhds.mpr fun i => tendsto_mod fun N => a N i).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => tendsto_mod fun N => b N i)
  have z : κ (D (x,y)) = 0 := (isClosed_eq cont continuous_const).mem_of_tendsto t
    (.of_forall fun N => show κ (D (u N,v N)) = 0 from (congrArg κ (e N)).trans (map_zero _))
  exact h ((map_eq_zero_iff κ κ.injective).mp z)

omit [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
  [TotallyDisconnectedSpace A] in
theorem gram_det [Fintype I] [DecidableEq I] (b : Basis I ℂ (End ℂ V))
    (u : I → A) (e : ∀ i, b i = σ (u i)) :
    (Matrix.of fun i j => character σ (u i * u j)).det ≠ 0 := by
  intro h
  obtain ⟨a,ne,z⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have v : ∑ i, a i • b i = 0 := by
    apply TraceRankBound.separates b
    intro i
    rw [zero_mul,map_zero,trace_mul_comm,Finset.mul_sum]
    simp only [mul_smul_comm,map_sum,map_smul,smul_eq_mul,e,← map_mul σ]
    simpa only [mulVec,dotProduct,of_apply,Pi.zero_apply,character,mul_comm] using congrFun z i
  exact ne (funext (Fintype.linearIndependent_iff.mp b.linearIndependent a v))

theorem irreducible_mod (c : PlaceContinuous κ σ) (ir : σ.IsIrreducible) :
    ∃ N : OpenNormalSubgroup A, ∀ {G : Type} [Group G] (i : G →* A), FullMod N i →
      (pull σ i).IsIrreducible := by
  classical
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) σ.asModule
  obtain ⟨J,fin,u,b,e⟩ := operator_basis ir
  have card := Module.finrank_eq_card_basis b
  have : Nonempty J := Fintype.card_pos_iff.mp (card ▸ finrank_pos (R := ℂ) (M := End ℂ V))
  obtain ⟨N,w⟩ := trace_det_open (f := character σ) (κ := κ) (c (trace ℂ V)) (gram_det b u e)
  refine ⟨N,fun {G} _ i h => ?_⟩
  choose y hy using fun j => h (u j)
  have ind := independent_of_trace_det (σ := σ) (w (i ∘ y) (i ∘ y) hy hy)
  apply irreducible_of_operators
  apply top_unique
  rw [← ind.span_eq_top_of_card_eq_finrank card.symm]
  exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨y j,rfl⟩)

theorem traceRankBound_of_quotients (c : Continuous fun x => κ (f x))
    (h : ∀ N : OpenNormalSubgroup A, ∃ (G : Type) (_ : Group G) (i : G →* A),
      FullMod N i ∧ ∃ σ : Representation ℂ G V, ∀ g, f (i g) = character σ g) :
    TraceRankBound V f := by
  intro J _ _ size x y
  by_contra ne
  obtain ⟨N,k⟩ := trace_det_open c ne
  obtain ⟨G,_,i,m,σ,e⟩ := h N
  choose u hu using fun j => m (x j)
  choose v hv using fun j => m (y j)
  apply k (i ∘ u) (i ∘ v) hu hv
  simp only [Function.comp_apply,← map_mul i,e]
  exact traceRankBound_character σ J size u v

end CatLib.Frobenius.External.Companion
