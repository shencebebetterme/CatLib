/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:55:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonEquations

/-! # Combining the weighted tests in one representation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]


variable {ι G : Type} [Group G]

def bundle (σ : ι → Representation ℂ G V) : Representation ℂ G (ι → V) where
  toFun g := LinearMap.pi fun i => (σ i g).comp (LinearMap.proj i)
  map_one' := LinearMap.ext fun v => funext fun i => by
    change σ i 1 (v i) = v i
    rw [map_one,Module.End.one_apply]
  map_mul' g h := LinearMap.ext fun v => funext fun i => by
    change σ i (g*h) (v i) = σ i g (σ i h (v i))
    rw [map_mul,Module.End.mul_apply]

def together (σ : ι → Representation ℂ G V) (b : ∀ i, cocycles₁ (Rep.of (σ i))) :
    cocycles₁ (Rep.of (bundle σ)) :=
  ⟨fun g i => b i g,(mem_cocycles₁_iff _).mpr fun g h => funext fun i =>
    (mem_cocycles₁_iff (b i)).mp (b i).2 g h⟩

omit [FiniteDimensional ℂ V] in
theorem bundle_ss [Fintype ι] {σ : ι → Representation ℂ G V}
    (s : ∀ i, (σ i).IsSemisimpleRepresentation) :
    (bundle σ).IsSemisimpleRepresentation := by
  let p := LinearMap.single (R := ℂ) (φ := fun _ : ι => V)
  refine Disk.Slots.by_images (fun _ => V) _ σ p ?_ ?_ s
  · intro i g v
    funext j
    change p i (σ i g v) j = σ j g (p i v j)
    by_cases h : j = i
    · subst j; simp [p]
    simp [p,Pi.single_eq_of_ne h]
  exact fun v => ⟨v,LinearMap.sum_single_apply _ v⟩

variable [Fintype ι]

def batch (d : ι → Sample r V) : Sample r (ι → V) where
  ρ := bundle (fun i => (d i).ρ)
  ss := bundle_ss (fun i => (d i).ss)
  b := together _ (fun i => (d i).b)
  σ := bundle (fun i => (d i).σ)
  semi := bundle_ss (fun i => (d i).semi)
  c := together _ (fun i => (d i).c)
  z := fun i => (d i).z

theorem proj {A : Type} (μ : Weights A) (f : A → ι → V) (i : ι) :
    lift μ f i = lift μ (fun g => f g i) := lift_map μ f (LinearMap.proj i)

theorem component {μ : Weights (Ordered r 4)} (d : ι → Sample r V)
    (h : (batch d).Solves μ) (i : ι) : (d i).Solves μ := by
  have eq (f : Ordered r 4 → ι → V) (g : Ordered r 4) :
      diff (batch d).σ (lift μ f) g i = diff (d i).σ (lift μ (fun a => f a i)) g := by
    change diff (d i).σ (lift μ f i) g = _
    rw [proj]
  refine ⟨?_,⟨funext fun g => ?_,?_⟩,?_⟩
  · exact (eq _ _).symm.trans (congrFun h.start i)
  · exact (eq _ _).symm.trans (congrFun (congrFun h.norm.solve g) i)
  · have a := congrFun h.norm.agree i
    rw [proj,proj] at a
    exact a
  obtain ⟨u,hu⟩ := h.corners
  refine ⟨fun w => u w i,fun e => ?_⟩
  obtain ⟨a,b,c⟩ := hu e
  have v := congrFun c i
  rw [Pi.sub_apply,Pi.sub_apply,proj,proj] at v
  exact ⟨congrFun a i,congrFun b i,v⟩

/-- Every individual system is finite-dimensional. No shared choices,
functoriality or natural transformations occur in this test. -/
def Tests (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    ∀ d : Sample r V, d.InSpan

theorem Tests.common (h : Tests r) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ μ : Weights (Ordered r 4), ∀ d : Sample r V, d.Solves μ := by
  apply Sample.shared
  intro s
  let d := fun i : s => i.val
  obtain ⟨a,e⟩ := (batch d).inSpan_iff.mp (h _ _)
  exact ⟨weight a,fun i m => component d e ⟨i,m⟩⟩

theorem Tests.pentagon (h : Tests r) (s : Edges r) : External.PentagonTests r :=
  pentagon_of_samples s h.common

end CatLib.Frobenius.Hodge.Weighted
