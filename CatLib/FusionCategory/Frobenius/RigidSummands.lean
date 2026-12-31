/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:57:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SummandReturn

/-! # Frobenius returns from rigidity on the simple summands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere External groupCohomology Constituent
open External.Companion (incl)

variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G]
    {π : Representation ℂ G V} {R : Representation ℂ (completion G) V}
    {α : completion G →ₜ* completion G}

/-- This allows arbitrary multiplicities and makes no assumption on
cohomology between distinct simple summands. -/
def RigidSummands (π : Representation ℂ G V) : Prop :=
  ∀ U : Subrepresentation π, U.toRepresentation.IsIrreducible → AdjointRigid U.toRepresentation

theorem AdjointRigid.summands (h : AdjointRigid π) (s : π.IsSemisimpleRepresentation) :
    RigidSummands π := fun U _ => Parabolic.constituent h s U

theorem covers_of_return {U : Subrepresentation R} (s : R.IsSemisimpleRepresentation)
    (h : Returns α U.toRepresentation) : CoversAfter α U := by
  obtain ⟨p,i,hp⟩ := Constituent.split s U
  obtain ⟨k,m,F,u,w⟩ := h
  refine ⟨k,m,U.toSubmodule.subtype.comp (F.comp p),fun g => ?_,fun y hy => ?_⟩
  · apply LinearMap.ext
    intro x
    change (F (p (R g x)) : V) = R (α^[k] g) (F (p x) : V)
    rw [hp]
    exact congrArg Subtype.val (LinearMap.congr_fun (w g) (p x))
  obtain ⟨x,d⟩ := ((End.isUnit_iff _).mp u).2 (⟨y,hy⟩ : U.toSubmodule)
  refine ⟨x,x.property,?_⟩
  change (F (p (x : V)) : V) = y
  rw [i,d]

theorem continuous_summand [FiniteDimensional ℂ V] (c : PlaceContinuous κ.toRingHom R)
    (s : R.IsSemisimpleRepresentation) (U : Subrepresentation R) :
    PlaceContinuous κ.toRingHom U.toRepresentation := by
  obtain ⟨p,i,hp⟩ := Constituent.split s U
  apply PlaceContinuous.operator
  intro x
  have e : (fun g => U.toRepresentation g x) = (fun g => p (R g (x : V))) := by
    funext g
    rw [hp,i]
  rw [e]
  exact (c.map (LinearMap.applyₗ (x : V))).map p

variable [Group.FG G] [FiniteDimensional ℂ V]

theorem RigidSummands.returns (h : RigidSummands (R.comp (External.Companion.incl G)))
    (s : Representation.IsSemisimpleRepresentation (R.comp (External.Companion.incl G)))
    (c : PlaceContinuous κ.toRingHom R) (a : Surjective α) : Returns α R := by
  have t := (discrete_ss c).mpr s
  apply returns_of_atoms t
  intro U aU
  have d := continuous_summand c t U
  let Z : Subrepresentation (pull R (External.Companion.incl G)) :=
    ⟨U.toSubmodule,fun g => U.apply_mem_toSubmodule (External.Companion.incl G g)⟩
  have w := irreducible_pull_dense d (incl_dense G) (irreducible_of_atom aU)
  have m : AdjointRigid (U.toRepresentation.comp (External.Companion.incl G)) := h Z w
  exact covers_of_return t (m.simple_return d a w)

end Association

end CatLib.Frobenius.Growth
