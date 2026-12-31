/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:57:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FramePrimitiveEquation

/-! # Functoriality and support of the difference between adjacent primitives -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Primitive
open Spectrum
variable {G : Type} [Group G] {V H : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ G V} {σ : G →* G}
    {U : End ℂ V} {A : (End ℂ H)ˣ} {B : G → H →ₗ[ℂ] V} {g k x y : G}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]

theorem recover {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {L : End ℂ X} (i : Injective L) (M : Submodule ℂ X) (st : ∀ z ∈ M, L z ∈ M)
    {x : X} (h : L x ∈ M) : x ∈ M := by
  let t := L.restrict st
  have j : Injective t := fun _ _ e => Subtype.ext (i (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective j ⟨L x,h⟩
  exact (show y.val = x from i (congrArg Subtype.val hy)) ▸ y.property


namespace System
variable (s : System ρ σ B U A)
include s

theorem transforms (q : radial (ρ g * U) = 1) (m : moves σ g x y) :
    change (ρ g * U) A (shifted ρ B U A g x) = shifted ρ B U A g y := by
  apply LinearMap.ext
  intro w
  obtain ⟨h,rfl⟩ := ((End.isUnit_iff _).mp A.isUnit).2 w
  have e := congrArg (fun a => B a (A.val h)) (show g * σ x = y * g from m)
  change B (g * σ x) (A.val h) = B (y*g) (A.val h) at e
  rw [s.law,s.law,← s.affine] at e
  rw [change_spec,End.mul_apply,shifted_apply,shifted_apply,map_add,map_sub,map_add,map_sub,
    s.acts m,s.at_origin q,map_add,eq_sub_of_add_eq e]
  abel

theorem fixed (q : radial (ρ g * U) = 1) (m : moves σ g x x) :
    shifted ρ B U A g x = 0 := by
  apply s.unique q
  rw [map_zero,equation,LinearMap.sub_apply,End.one_apply,s.transforms q m,sub_self]

theorem primitive (q : radial (ρ g * U) = 1) (m : moves σ g x x) (v : H) :
    ρ x (origin ρ B U A g v) - origin ρ B U A g v = B x v := by
  have a := DFunLike.congr_fun (s.fixed q m) v
  rw [shifted_apply,LinearMap.zero_apply,sub_add_eq_add_sub,← sub_sub_eq_add_sub] at a
  exact (sub_eq_zero.mp a).symm

theorem gap (q : radial (ρ g * U) = 1) (q' : radial (ρ (k*g) * U) = 1) :
    equation ρ U A (k*g) (origin ρ B U A g - origin ρ B U A (k*g)) =
      shifted ρ B U A g k := by
  rw [map_sub,s.solved q']
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := ((End.isUnit_iff _).mp A.isUnit).2 v
  rw [LinearMap.sub_apply,equation,LinearMap.sub_apply,End.one_apply,LinearMap.sub_apply,
    change_spec,End.mul_apply,map_mul,End.mul_apply,s.at_origin q,LinearMap.neg_apply,
    s.law,map_add,shifted_apply]
  abel

omit [FiniteDimensional ℂ V] in
theorem shifted_law (g x y : G) :
    shifted ρ B U A g (x*y) =
      (ρ x).comp (shifted ρ B U A g y) + shifted ρ B U A g x := by
  apply LinearMap.ext
  intro h
  rw [LinearMap.add_apply,LinearMap.comp_apply,shifted_apply,shifted_apply,shifted_apply,
    s.law,map_mul,End.mul_apply,map_add,map_sub]
  abel

theorem span {F : Type} [Group F] {ι : F →* G} {α : F → F} (f : F)
    (q : radial (ρ g * U) = 1) (q' : radial (ρ (ι f*g) * U) = 1)
    (e : ∀ x, moves σ g (ι x) (ι (α x))) :
    origin ρ B U A g - origin ρ B U A (ι f*g) ∈
      Submodule.span ℂ (range fun x => shifted ρ B U A g (ι x)) := by
  let M := Submodule.span ℂ (range fun x => shifted ρ B U A g (ι x))
  have m (x : F) : shifted ρ B U A g (ι x) ∈ M := Submodule.subset_span ⟨x,rfl⟩
  apply recover (s.unique q') M _ (by rw [s.gap q q']; exact m f)
  suffices M ≤ M.comap (equation ρ U A (ι f*g)) from fun _ h => this h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  change equation ρ U A (ι f*g) (shifted ρ B U A g (ι x)) ∈ M
  rw [equation,LinearMap.sub_apply,End.one_apply]
  apply M.sub_mem (m x)
  have t := M.sub_mem (m (f * α x)) (m f)
  rw [map_mul,s.shifted_law,add_sub_cancel_right] at t
  rw [← s.transforms q (e x)] at t
  rw [map_mul,mul_assoc]
  exact t

end System

end Primitive

end CatLib.Frobenius.Growth
