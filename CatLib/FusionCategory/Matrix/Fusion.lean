/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:51:27 +08:00
-/
module

public import CatLib.FusionCategory.Matrix.Realization
public import CatLib.FusionCategory.Matrix.Monoidal.Laws
public import CatLib.FusionCategory.FSymbol.Fusion

/-! # Rigidity and fusion of the matrix model from vacuum coefficients -/

@[expose] public section
noncomputable section
namespace FusionMat.Coherent
open CategoryTheory CatLib

variable {k S : Type*} [Field k] [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)]
  {F G : S → S → S → S → S → S → k} {e : S} (h : Coherent N F G e)

/-- The two zigzags for the specified dual labels can be checked on the input
matrices. The inverse only needs to agree on admissible entries. -/
theorem rigid (dual : S → S) (hd : Function.Involutive dual) (d : ∀ s, N s (dual s) e)
    (c : S → k) (forward : ∀ s, c s * F s (dual s) s s e e = 1)
    (backward : ∀ s, c s * G (dual s) s (dual s) (dual s) e e = 1) :
    letI := monoidalCategory N F G e h
    Nonempty (RigidCategory (Obj k S)) := by
  let _ := monoidalCategory N F G e h
  let _ := monoidalPreadditiveB N F G e h
  let _ := monoidalLinear N F G e h
  let _ := hasFiniteBiproducts (k := k) (S := S)
  have eq := realization_fSymbol h
  have inv : FSymbol.IsInverse N (realization h).fSymbol G := eq.symm ▸ h.2.2.1
  refine (realization h).nonempty_rigidCategory (realization_isUnital h)
    (realization_generates h) dual hd.surjective c ?_ ?_
  · rw [eq]
    exact forward
  · intro s
    have dd : N (dual s) s e := by simpa only [hd s] using d (dual s)
    rw [(realization h).fSymbol_isInverse.eq_of_isInverse inv dd
      ((h.2.2.2.2.1 _ _).mpr rfl) (d s) ((h.2.2.2.2.2 _ _).mpr rfl)]
    exact backward s

/-- Equip the matrix category with the fusion structure from the given
associator and a proof of rigidity. -/
@[instance_reducible] def fusion (r : letI := monoidalCategory N F G e h
                Nonempty (RigidCategory (Obj k S))) : FusionCategory k (Obj k S) := by
  letI := monoidalCategory N F G e h
  letI := monoidalPreadditiveB N F G e h
  letI := monoidalLinear N F G e h
  letI := hasFiniteBiproducts (k := k) (S := S)
  letI := (realization h).isFusion (Iso.refl _) (realization_generates h) r
  letI := AdmitsMultitensor.rigidCategory k (Obj k S)
  exact AdmitsFusion.withDuals k (Obj k S)

end FusionMat.Coherent
