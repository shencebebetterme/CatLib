/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:49:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourAverage
public import CatLib.FusionCategory.Frobenius.OrderedForms

/-! # Scalar weights for simultaneous linear lifts

The shared weights in NonlinearHodge's
[TrimmedDiskCohomology](https://github.com/NianziLi/NonlinearHodge/blob/f2646c5d63ee9db52dcc68a4b120bac76ffa15c6/NonlinearBKNMorphism/NonlinearBKNMorphism/Geometry/HodgeVariation/TrimmedDiskCohomology.lean)
suggest using the same coefficients on all restrictions. We work with
algebraic duals and twisted group cocycles. No analytic compactness or
identification with tangent bundle cohomology is used here. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000


abbrev Weights (G : Type) := Dual ℂ (G → ℂ)

variable {G V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def value (μ : Weights G) (f : G → V) : V :=
  (evalEquiv ℂ V).symm {
    toFun := fun L => μ (fun g => L (f g))
    map_add' := fun L K => map_add μ (fun g => L (f g)) (fun g => K (f g))
    map_smul' := fun a L => map_smul μ a (fun g => L (f g)) }

theorem pair (μ : Weights G) (f : G → V) (L : Dual ℂ V) :
    L (value μ f) = μ (fun g => L (f g)) :=
  apply_evalEquiv_symm_apply ℂ V L _

theorem ext {v w : V} (h : ∀ L : Dual ℂ V, L v = L w) : v = w :=
  (evalEquiv ℂ V).injective (LinearMap.ext h)

theorem natural (μ : Weights G) (f : G → V) (L : V →ₗ[ℂ] W) :
    L (value μ f) = value μ (fun g => L (f g)) := by
  apply ext
  intro K
  exact (pair μ f (K.comp L)).trans (pair μ _ K).symm

def lift (μ : Weights G) : (G → V) →ₗ[ℂ] V where
  toFun := value μ
  map_add' f h := by
    apply ext
    intro L
    rw [map_add,pair,pair,pair]
    simp only [Pi.add_apply,map_add]
    exact map_add μ (fun g => L (f g)) (fun g => L (h g))
  map_smul' a f := by
    apply ext
    intro L
    rw [map_smul,pair,pair]
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    exact map_smul μ a (fun g => L (f g))

theorem lift_map (μ : Weights G) (f : G → V) (L : V →ₗ[ℂ] W) :
    L (lift μ f) = lift μ (fun g => L (f g)) := natural _ _ _

theorem lift_sub (μ : Weights G) (f h : G → V) :
    lift μ (fun g => f g - h g) = lift μ f - lift μ h :=
  map_sub (lift μ) f h

def weight (a : G →₀ ℂ) : Weights G where
  toFun f := ∑ g ∈ a.support, a g * f g
  map_add' f h := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weighted_sum (a : G →₀ ℂ) (f : G → V) :
    lift (weight a) f = ∑ g ∈ a.support, a g • f g := by
  apply ext
  intro L
  rw [show lift (weight a) f = value (weight a) f from rfl,pair,map_sum]
  simp only [weight,LinearMap.coe_mk,AddHom.coe_mk,map_smul,smul_eq_mul]

theorem lift_mem_span (μ : Weights G) (f : G → V) :
    lift μ f ∈ Submodule.span ℂ (Set.range f) := by
  by_contra h
  obtain ⟨L,n,k⟩ := Submodule.exists_le_ker_of_notMem h
  change L (value μ f) ≠ 0 at n
  rw [pair,show (fun g => L (f g)) = 0 from
    funext fun g => k (Submodule.subset_span (Set.mem_range_self g)),map_zero] at n
  exact n rfl

theorem finite_weights (μ : Weights G) (f : G → V) :
    ∃ a : G →₀ ℂ, lift (weight a) f = lift μ f := by
  obtain ⟨a,h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (lift_mem_span μ f)
  exact ⟨a,(weighted_sum a f).trans h⟩

end CatLib.Frobenius.Hodge.Weighted
