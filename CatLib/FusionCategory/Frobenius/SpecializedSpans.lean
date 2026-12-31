/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:47:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedScalars
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Specialization preserves solvability of finite-rank systems -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {I J : Type} {x : I → ℂ} {X : Stage → I → ℂ}
    {a : J → I → ℂ} {A : Stage → J → I → ℂ}

theorem mem_columns (x : I → ℂ) (a : J → I → ℂ) :
    x ∈ Submodule.span ℂ (Set.range a) ↔
      ∃ (l : Finset J) (c : J → ℂ), ∀ i, (∑ j ∈ l, c j * a j i) = x i := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    exact ⟨c.support,c,fun i => by
      simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc i⟩
  rintro ⟨l,c,h⟩
  have e : (∑ j ∈ l, c j • a j) = x := by
    funext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h i
  rw [← e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _))

theorem Tracks.columns (h : Tracks x X)
    (k : Tracks (fun p : J × I => a p.1 p.2) (fun s p => A s p.1 p.2))
    (m : x ∈ Submodule.span ℂ (Set.range a)) :
    ∀ᶠ s in atTop, X s ∈ Submodule.span ℂ (Set.range (A s)) := by
  obtain ⟨l,c,t⟩ := (mem_columns _ _).mp m
  have d : Tracks (fun i => ∑ j ∈ l, c j * a j i)
      (fun s i => ∑ j ∈ l, atPoint s (c j) * A s j i) :=
    Tracks.sum l fun j _ => (Tracks.scalar (c j)).mul (k.reindex fun i => (j,i))
  exact (d.same h t).mono fun s v => (mem_columns _ _).mpr ⟨l,fun j => atPoint s (c j),v⟩

theorem separation (p : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ p]
    (m : ∀ j, a j ∈ p) (bad : x ∉ Submodule.span ℂ (Set.range a)) :
    ∃ (l : Finset I) (c : I → ℂ), (∑ i ∈ l, c i * x i) ≠ 0 ∧
      ∀ j, ∑ i ∈ l, c i * a j i = 0 := by
  obtain ⟨f,ne,le⟩ := Submodule.exists_le_ker_of_notMem bad
  let q := p ⊔ Submodule.span ℂ {x}
  let L (i : I) : q →ₗ[ℂ] ℂ := (LinearMap.proj i).comp q.subtype
  have k : (⨅ i, (L i).ker) ≤ (f.comp q.subtype).ker := by
    intro w h
    have z : w = 0 := Subtype.ext (funext fun i => ((iInf_le (fun j => (L j).ker) i) h : L i w = 0))
    rw [z]
    exact zero_mem _
  obtain ⟨c,e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker k)
  have eq (y : I → ℂ) (hy : y ∈ q) : (∑ i ∈ c.support, c i * y i) = f y := by
    have t := LinearMap.congr_fun e (⟨y,hy⟩ : q)
    simp only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at t
    exact t
  refine ⟨c.support,c,?_,fun j => ?_⟩
  · rwa [eq x (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))]
  rw [eq _ (Submodule.mem_sup_left (m j))]
  exact le (Submodule.subset_span (Set.mem_range_self j))

theorem Tracks.columns_iff (h : Tracks x X)
    (k : Tracks (fun p : J × I => a p.1 p.2) (fun s p => A s p.1 p.2))
    (p : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ p] (m : ∀ j, a j ∈ p) :
    ∀ᶠ s in atTop, X s ∈ Submodule.span ℂ (Set.range (A s)) ↔
      x ∈ Submodule.span ℂ (Set.range a) := by
  by_cases b : x ∈ Submodule.span ℂ (Set.range a)
  · exact (h.columns k b).mono fun _ v => iff_of_true v b
  obtain ⟨l,c,ne,van⟩ := separation p m b
  have d : Tracks (fun j => ∑ i ∈ l, c i * a j i)
      (fun s j => ∑ i ∈ l, atPoint s (c i) * A s j i) :=
    Tracks.sum l fun i _ => (Tracks.scalar (c i)).mul (k.reindex fun j => (j,i))
  have u : Tracks (fun _ : Unit => ∑ i ∈ l, c i * x i)
      (fun s _ => ∑ i ∈ l, atPoint s (c i) * X s i) :=
    Tracks.sum l fun i _ => (Tracks.scalar (c i)).mul (h.reindex fun _ => i)
  filter_upwards [d.same Tracks.zero van,u.eq,eventually_ne ne] with s w e nz
  refine iff_of_false (fun v => nz ?_) b
  let f : (I → ℂ) →ₗ[ℂ] ℂ := ∑ i ∈ l, atPoint s (c i) • (LinearMap.proj i)
  have le : Submodule.span ℂ (Set.range (A s)) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change A s j ∈ f.ker
    simpa only [LinearMap.mem_ker,f,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.proj_apply,smul_eq_mul] using w j
  rw [e ()]
  simpa only [LinearMap.mem_ker,f,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul] using le v

end CatLib.Frobenius.AlgebraicPoints
