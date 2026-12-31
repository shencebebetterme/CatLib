/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:42:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SheetAvoidance
public import CatLib.FusionCategory.Frobenius.AdicDifferential
public import CatLib.FusionCategory.Frobenius.FixedLift
public import CatLib.FusionCategory.Frobenius.SpectralNormalization

/-! # The triangular extension attached to a linear family of cocycles -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Family
open Spectrum adicCocycles
variable {G : Type} [Group G] [TopologicalSpace G]
    {V H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ G V} {U : End ℂ V} {A : End ℂ H}
    {σ : G →ₜ* G}

variable (B : H →ₗ[ℂ] adicCocycles κ.toRingHom ρ)

def value (g : G) : H →ₗ[ℂ] V := (adicCocycles.eval g).comp B

theorem law (g h : G) (x : H) :
    value B (g*h) x = ρ g (value B h x) + value B g x :=
  adicCocycles.law (B x) g h

@[simp] theorem one (x : H) : value B 1 x = 0 := eval_one (B x)

def extension : Representation ℂ G (V × H) where
  toFun g := (((ρ g).comp (LinearMap.fst ℂ V H)) +
    (value B g).comp (LinearMap.snd ℂ V H)).prod (LinearMap.snd ℂ V H)
  map_one' := by
    apply LinearMap.ext
    rintro ⟨v,h⟩
    change (ρ 1 v + value B 1 h,h) = (v,h)
    rw [map_one,End.one_apply,one,add_zero]
  map_mul' a b := by
    apply LinearMap.ext
    rintro ⟨v,h⟩
    change (ρ (a*b) v + value B (a*b) h,h) =
      (ρ a (ρ b v + value B b h) + value B a h,h)
    rw [map_mul,End.mul_apply,law,map_add,add_assoc]

theorem apply (g : G) (v : V) (h : H) :
    extension B g (v,h) = (ρ g v + value B g h,h) := rfl

theorem cont [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (c : PlaceContinuous κ.toRingHom ρ) : PlaceContinuous κ.toRingHom (extension B) := by
  apply PlaceContinuous.operator
  rintro ⟨v,h⟩
  have d := ((c.map (LinearMap.applyₗ v)).add (adicCocycles.continuous (B h))).map
    (LinearMap.inl ℂ V H)
  simpa only [LinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using! d.add (.const (0,h))

theorem primary (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom ρ)
    (q : Avoids κ p ρ) (g : G) (a : Primary p g) : extension B g = 1 := by
  apply LinearMap.ext
  rintro ⟨v,h⟩
  have t := q.primary c g a
  have e : value B g h = 0 := primary_cocycle_zero hp (B h).val (B h).property g a t
  rw [apply,t,e,End.one_apply,add_zero,End.one_apply]

theorem principal (s : (extension B).IsSemisimpleRepresentation) (h : H) :
    ∃ v : V, ∀ g, ρ g v + value B g h = v := by
  let K : Subrepresentation (extension B) := {
    toSubmodule := LinearMap.ker (LinearMap.snd ℂ V H)
    apply_mem_toSubmodule := fun _ _ q => q }
  obtain ⟨⟨v,t⟩,m,k⟩ := Constituent.fixedLift_of_semisimple s K (0,h) (fun g => by
    change h - h = 0
    exact sub_self _)
  change t - h = 0 at m
  obtain rfl := sub_eq_zero.mp m
  exact ⟨v,fun g => congrArg Prod.fst (k g)⟩

def Equivariant (σ : G →ₜ* G) (U : End ℂ V) (A : End ℂ H) : Prop :=
  ∀ g h, U (value B g h) = value B (σ g) (A h)

variable {B}

theorem Equivariant.block (e : Equivariant B σ U A)
    (t : ∀ g, U * ρ g = ρ (σ g) * U) (g : G) :
    U.prodMap A * extension B g = extension B (σ g) * U.prodMap A := by
  apply LinearMap.ext
  rintro ⟨v,h⟩
  change (U (ρ g v + value B g h),A h) = (ρ (σ g) (U v) + value B (σ g) (A h),A h)
  rw [map_add,e g h,← End.mul_apply,t,End.mul_apply]

theorem block_radial [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (u : radial U = 1) (a : radial A = 1) : radial (U.prodMap A) = 1 := by
  apply LinearMap.ext
  intro z
  have d := natural (fun v => (‖v‖ : ℂ)) (LinearMap.fst ℂ V H) (S := U.prodMap A)
    (T := U) (fun _ => rfl) z
  have k := natural (fun v => (‖v‖ : ℂ)) (LinearMap.snd ℂ V H) (S := U.prodMap A)
    (T := A) (fun _ => rfl) z
  change radial U z.1 = (radial (U.prodMap A) z).1 at d
  change radial A z.2 = (radial (U.prodMap A) z).2 at k
  rw [u] at d
  rw [a] at k
  exact Prod.ext d.symm k.symm

end Family

end CatLib.Frobenius.Growth
