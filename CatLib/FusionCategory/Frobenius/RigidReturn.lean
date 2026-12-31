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

def translate (α : completion G →ₜ* completion G)
    (R : Representation ℂ (completion G) V) (i : ℕ) : Representation ℂ G V :=
  (R.comp (Pencil.power α.toMonoidHom i)).comp (External.Companion.incl G)

theorem translate_apply (i : ℕ) (g : G) :
    translate α R i g = R (α^[i] (External.Companion.incl G g)) := by
  rw [translate,MonoidHom.comp_apply,MonoidHom.comp_apply,Pencil.power_iterate]
  rfl

/-- Equality of two discrete characters gives a return of the character
on the completion, after cancelling the initial iterates. -/
theorem trace_return {i j : ℕ} (ij : i < j) (c : PlaceContinuous κ.toRingHom R)
    (a : Surjective α) (h : character (translate α R i) = character (translate α R j))
    (g : completion G) : character R g = character R (α^[j-i] g) := by
  have eq (x) : character R (α^[i] x) = character R (α^[j] x) :=
    ((c.map (LinearMap.trace ℂ V)).comp (α.continuous.iterate i)).dense_ext
      ((c.map (LinearMap.trace ℂ V)).comp (α.continuous.iterate j)) (incl_dense G)
      (fun g => by
        have m := congrFun h g
        rw [character,character,translate_apply,translate_apply] at m
        exact m) x
  obtain ⟨x,rfl⟩ := a.iterate i g
  rw [← iterate_add_apply,Nat.sub_add_cancel ij.le]
  exact eq x

theorem trace_return_of_finite (c : PlaceContinuous κ.toRingHom R) (a : Surjective α)
    (h : (Set.range fun i => character (translate α R i)).Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ g, character R g = character R (α^[k] g) := by
  obtain ⟨i,j,ij,e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun i => character (translate α R i))
    (fun i => Set.mem_range_self (f := fun i => character (translate α R i)) i) h
  exact ⟨_,Nat.sub_pos_of_lt ij,trace_return ij c a e⟩

theorem simple_of_trace_return [FiniteDimensional ℂ V] (i : R.IsIrreducible) (hk : 0 < k)
    (t : ∀ g, character R g = character R (α^[k] g)) : Returns α R := by
  obtain ⟨L,_,e⟩ := special_intertwiner R (R.comp (Pencil.power α.toMonoidHom k))
    i (fun g => by
      change character R g = character R (Pencil.power α.toMonoidHom k g)
      rw [Pencil.power_iterate]; exact t g)
  refine ⟨k,hk,L.val,L.isUnit,fun g => ?_⟩
  have u := e g
  rw [MonoidHom.comp_apply,Pencil.power_iterate] at u
  exact u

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
  exact trace_return_of_finite c a (CharacterFamily.finite_range (S := ∅) Q d (by simp))

theorem AdjointRigid.simple_return (h : AdjointRigid (R.comp (External.Companion.incl G)))
    (c : PlaceContinuous κ.toRingHom R) (a : Surjective α)
    (i : Representation.IsIrreducible (R.comp (External.Companion.incl G))) : Returns α R := by
  obtain ⟨k,pos,t⟩ := h.returns_trace c a
  exact simple_of_trace_return (irreducible_of_pull (External.Companion.incl G) i) pos t

end Association

end CatLib.Frobenius.Growth
