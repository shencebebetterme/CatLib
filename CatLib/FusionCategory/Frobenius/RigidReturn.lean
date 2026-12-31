/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:55:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfiniteReturn
public import CatLib.FusionCategory.Frobenius.FrobeniusPeriod

/-! # Finite Frobenius orbits of simple cohomologically rigid systems -/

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

def Returns (α : completion G →ₜ* completion G) (R : Representation ℂ (completion G) V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ U : End ℂ V, IsUnit U ∧ ∀ g, U * R g = R (α^[k] g) * U

variable [Group.FG G] [FiniteDimensional ℂ V]

/-- On the discrete generators every translate belongs to the finite
set of rigid characters. Continuity then gives a return on the full
profinite group, and surjectivity cancels the initial segment. -/
theorem AdjointRigid.returns_trace (h : AdjointRigid (R.comp (External.Companion.incl G)))
    (c : PlaceContinuous κ.toRingHom R) (a : Surjective α) :
    ∃ k : ℕ, 0 < k ∧ ∀ g, character R g = character R (α^[k] g) := by
  let t (j : ℕ) : completion G →ₜ* completion G := ⟨Pencil.power α.toMonoidHom j,by
    have e : (Pencil.power α.toMonoidHom j : completion G → completion G) = α^[j] :=
      funext (Pencil.power_iterate _ _)
    change Continuous (Pencil.power α.toMonoidHom j)
    rw [e]
    exact α.continuous.iterate _⟩
  have b (j : ℕ) : t j = (α^[j] : completion G → completion G) :=
    funext (Pencil.power_iterate _ _)
  let Q (j) := (R.comp (t j).toMonoidHom).comp (External.Companion.incl G)
  have d (j) : AdjointRigid (Q j) := h.precomp c (α := t j) (by
    rw [b]; exact a.iterate _)
  have l : (Set.range (fun i => character (Q i))).Finite :=
    CharacterFamily.finite_range (S := ∅) Q d (by simp)
  obtain ⟨i,j,ij,e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun i => character (Q i)) (fun i => Set.mem_range_self (f := fun i => character (Q i)) i) l
  have eq (x) : character R (t i x) = character R (t j x) :=
    c.map (LinearMap.trace ℂ V) |>.comp (t i).continuous |>.dense_ext
      ((c.map (LinearMap.trace ℂ V)).comp (t j).continuous) (incl_dense G)
      (fun g => congrFun e g) x
  refine ⟨j-i,by omega,fun g => ?_⟩
  obtain ⟨x,rfl⟩ := a.iterate i g
  rw [← iterate_add_apply,Nat.sub_add_cancel ij.le,← b,← b]
  exact eq x

theorem AdjointRigid.simple_return (h : AdjointRigid (R.comp (External.Companion.incl G)))
    (c : PlaceContinuous κ.toRingHom R) (a : Surjective α)
    (i : Representation.IsIrreducible (R.comp (External.Companion.incl G))) : Returns α R := by
  obtain ⟨k,pos,t⟩ := h.returns_trace c a
  obtain ⟨L,_,e⟩ := special_intertwiner R (R.comp (Pencil.power α.toMonoidHom k))
    (irreducible_of_pull (External.Companion.incl G) i) (fun g => by
      change character R g = character R (Pencil.power α.toMonoidHom k g)
      rw [Pencil.power_iterate]; exact t g)
  refine ⟨k,pos,L.val,L.isUnit,fun g => ?_⟩
  have u := e g
  rw [MonoidHom.comp_apply,Pencil.power_iterate] at u
  exact u

end Association

end CatLib.Frobenius.Growth
