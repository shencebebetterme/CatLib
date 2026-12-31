/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:53:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AperiodicTests
public import CatLib.FusionCategory.Frobenius.ProfiniteAction
public import CatLib.FusionCategory.Frobenius.ProfiniteImages
public import CatLib.FusionCategory.Frobenius.GeometricMonodromy
public import CatLib.FusionCategory.Frobenius.ProfiniteAlgebra

/-! # Surjective actions on finitely generated profinite completions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000


namespace Association
open Sphere External groupCohomology Constituent
open External.Companion (incl)

variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G]
    {π : Representation ℂ G V} {R : Representation ℂ (completion G) V}
    {α : completion G →ₜ* completion G}

open Specialization.Images

/-- Surjectivity makes precomposition injective on a finite set of maps.
Consequently every finite quotient factors through the map. -/
theorem completion_injective [Group.FG G] (a : Surjective α) : Injective α := by
  intro x y e
  apply Specialization.Images.separate
  intro N
  have := finite_continuous_hom (External.Companion.incl G) (incl_dense G) (Specialization.Images.Part N)
  let t (q : completion G →ₜ* Specialization.Images.Part N) := q.comp α
  have i : Injective t := by
    intro q w h
    apply DFunLike.ext
    intro z
    obtain ⟨u,rfl⟩ := a z
    exact DFunLike.congr_fun h u
  obtain ⟨u,d⟩ := Finite.surjective_of_injective i
    (⟨Specialization.Images.project N,QuotientGroup.continuous_mk⟩ : completion G →ₜ* Specialization.Images.Part N)
  exact (DFunLike.congr_fun d x).symm.trans
    ((congrArg u e).trans (DFunLike.congr_fun d y))

theorem completion_equiv [Group.FG G] (a : Surjective α) :
    ∃ φ : completion G ≃ₜ* completion G, ∀ x, φ x = α x := by
  let e := MulEquiv.ofBijective α.toMonoidHom ⟨completion_injective a,a⟩
  have c : Continuous e := α.continuous
  let w := e.toEquiv.toHomeomorphOfContinuousClosed c c.isClosedMap
  exact ⟨⟨e,c,w.continuous_symm⟩,fun _ => rfl⟩

/-- Absolute cohomological rigidity of the endomorphism system. -/
def AdjointRigid (π : Representation ℂ G V) : Prop :=
  Parabolic ∅ (Rep.of (π.linHom π))

variable [Group.FG G] [FiniteDimensional ℂ V]

theorem adjoint_iff (c : PlaceContinuous κ.toRingHom R) :
    AdjointRigid (R.comp (External.Companion.incl G)) ↔
      ContinuousRigid κ.toRingHom (R.linHom R) := by
  rw [AdjointRigid,pull_linHom R (External.Companion.incl G)]
  refine ⟨continuousRigid_of_parabolic (incl_dense G) (Nat.one_pos) (by simp) c.linHom,?_⟩
  intro h b _
  obtain ⟨B,d,z⟩ := extend_cocycle c.linHom b
  obtain ⟨x,u⟩ := h B d
  exact (H1π_eq_zero_iff b).mpr ⟨x,funext fun g => (u _).trans (z g)⟩

theorem AdjointRigid.precomp (h : AdjointRigid (R.comp (External.Companion.incl G)))
    (c : PlaceContinuous κ.toRingHom R) (a : Surjective α) :
    AdjointRigid ((R.comp α.toMonoidHom).comp (External.Companion.incl G)) := by
  obtain ⟨φ,m⟩ := completion_equiv a
  apply (adjoint_iff (R := R.comp α.toMonoidHom) (c.comp α.continuous)).mpr
  have e : α.toMonoidHom = φ.toMulEquiv.toMonoidHom :=
    MonoidHom.ext fun g => (m g).symm
  rw [e]
  rw [pull_linHom R φ.toMulEquiv.toMonoidHom]
  exact ((adjoint_iff c).mp h).precomp φ

end Association

end CatLib.Frobenius.Growth
