/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:34:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CohomologyAction

/-! # Functoriality of continuous cohomology in degree one

A continuous group map and a compatible linear map on coefficients
give a map in degree one. The construction also records equivariance
under a pair of automorphisms, for use with Frobenius on different groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {B Q V W K : Type} [Group B] [Group Q] [TopologicalSpace B] [TopologicalSpace Q]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [NormedField K] {κ : ℂ →+* K} {q : B →* Q}
  {α : Representation ℂ B V} {τ : Representation ℂ Q W}

/-- A map from the coefficient system on Q to one on B over q. -/
structure CoefficientMap (q : B →* Q) (τ : Representation ℂ Q W)
    (α : Representation ℂ B V) where
  cont : Continuous q
  linear : W →ₗ[ℂ] V
  equivariant : ∀ b w, linear (τ (q b) w) = α b (linear w)

namespace CoefficientMap

variable (f : CoefficientMap q τ α)

variable (κ) in
def cocycle : adicCocycles κ τ →ₗ[ℂ] adicCocycles κ α where
  toFun z := ⟨⟨fun b => f.linear (eval (q b) z),(groupCohomology.mem_cocycles₁_iff _).mpr (by
    intro b x
    change f.linear (eval (q (b*x)) z) = α b (f.linear (eval (q x) z)) + f.linear (eval (q b) z)
    rw [map_mul,law,map_add,f.equivariant])⟩,
    ((adicCocycles.continuous z).comp f.cont).map f.linear⟩
  map_add' z w := adicCocycles.ext (fun b => map_add f.linear (eval (q b) z) (eval (q b) w))
  map_smul' a z := adicCocycles.ext (fun b => map_smul f.linear a (eval (q b) z))

@[simp] theorem eval_cocycle (z : adicCocycles κ τ) (b : B) :
    eval b (f.cocycle κ z) = f.linear (eval (q b) z) := rfl

variable (κ) in
def first : adicH1 κ τ →ₗ[ℂ] adicH1 κ α :=
  mkClass κ α ∘ₗ f.cocycle κ ∘ₗ CoefficientAction.sectionMap

theorem first_class (z : adicCocycles κ τ) :
    f.first κ (mkClass κ τ z) = mkClass κ α (f.cocycle κ z) := by
  let x := mkClass κ τ z
  let y := CoefficientAction.sectionMap x
  have hy : mkClass κ τ y = mkClass κ τ z := DFunLike.congr_fun
    ((mkClass κ τ).exists_rightInverse_of_surjective (range_eq_top.mpr onto)).choose_spec x
  have k : mkClass κ τ (y - z) = 0 := by rw [map_sub (mkClass κ τ),hy,sub_self]
  obtain ⟨v,h⟩ := (class_zero _).mp k
  change mkClass κ α (f.cocycle κ y) = _
  rw [← sub_eq_zero,← map_sub (mkClass κ α),class_zero]
  refine ⟨f.linear v,fun b => ?_⟩
  rw [← f.equivariant,← map_sub,h]
  exact map_sub f.linear (eval (q b) y) (eval (q b) z)

theorem surjection (s : Function.Surjective q) (j : Function.Injective f.linear)
    (k : ∀ v ∈ (pull α q.ker.subtype).invariants, ∃ w, f.linear w = v) :
    Function.Injective (f.first κ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := onto x
  rw [first_class,class_zero] at hx
  obtain ⟨v,h⟩ := hx
  have m : v ∈ (pull α q.ker.subtype).invariants := by
    rintro ⟨b,hb⟩
    apply sub_eq_zero.mp
    change α b v - v = 0
    rw [h,eval_cocycle,MonoidHom.mem_ker.mp hb,eval_one,map_zero]
  obtain ⟨w,rfl⟩ := k v m
  apply (class_zero z).mpr
  refine ⟨w,fun x => ?_⟩
  obtain ⟨b,rfl⟩ := s x
  apply j
  rw [map_sub,f.equivariant,h,eval_cocycle]

variable {A U : Type} [Group A] [Group U] [TopologicalSpace A] [TopologicalSpace U]
  {ρ : Representation ℂ A V} {σ : Representation ℂ U W}

theorem natural (c : PlaceContinuous κ α) (d : PlaceContinuous κ τ)
    (E : CoefficientAction ρ α) (F : CoefficientAction σ τ)
    (a : A) (u : U) (l : ∀ v, ρ a (f.linear v) = f.linear (σ u v))
    (p : ∀ b, q (E.act a⁻¹ b) = F.act u⁻¹ (q b)) (x : adicH1 κ τ) :
    E.h1 c a (f.first κ x) = f.first κ (F.h1 d u x) := by
  obtain ⟨z,rfl⟩ := onto x
  rw [first_class,E.h1_class,F.h1_class,first_class]
  apply congrArg (mkClass κ α)
  apply adicCocycles.ext
  intro b
  rw [E.z1_apply,eval_cocycle,l,p,eval_cocycle,F.z1_apply]

variable (τ) in
def restrict (hc : Continuous q) : CoefficientMap q τ (pull τ q) where
  cont := hc
  linear := LinearMap.id
  equivariant _ _ := rfl

end CoefficientMap

end CatLib.Frobenius.External.Companion
