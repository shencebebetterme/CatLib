/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:41:02 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.SplittingTarget

/-! # Super splitting after successive scalar extensions

Deligne, *Catégories tensorielles* (2002), Proposition 2.9(ii) ⇒ (i).
For a dualizable object killed by a Schur functor, each nonzero remainder
yields another even or odd line after extension of scalars. A degree n
permutation relation excludes n independent summands, so the procedure
terminates. The final family of projections adds up to the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SplittingTarget
open TensorPermutation
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}

theorem extract_unit (X : C.obj) [HasRightDual X]
    (h : ∀ n, symmetrizer k X n ≠ 0) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D),
      Nonempty (Retract (𝟙_ D.obj) (e.F.obj X)) := by
  have : HasLimits C.obj := hasLimits_of_hasColimits_of_hasSeparator
  have := hasLimitsOfSizeShrink.{0,0} C.obj
  have := hasColimitsOfSizeShrink.{0,0} C.obj
  obtain ⟨B,m,c,nz,⟨r⟩⟩ := (symmetrizer_ne_zero_iff_split k X).mp h
  refine ⟨C.modules B nz,C.extendScalars B nz,?_⟩
  change Nonempty (Retract (𝟙_ (LocalModules B)) ((LocalModules.symmetricFree B).obj X))
  exact ⟨⟨ObjectProperty.homMk r.i,ObjectProperty.homMk r.r,
    ObjectProperty.hom_ext _ r.retract⟩⟩

variable {X L : C.obj} (u : OddLine L) [HasRightDual L] [HasRightDual X]
include u

/-- Remove one more line from a nonzero complement. -/
theorem more_lines {n : ℕ} (P : OrthogonalLines X n) (hP : P.IsSuper L)
    (h : P.total ≠ 𝟙 X) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D)
      (Q : OrthogonalLines (e.F.obj X) (n+1)), Q.IsSuper (e.F.obj L) := by
  obtain ⟨R,d,p,nz,a,b⟩ := P.remainder h
  rcases u.split_alternative k R nz with even | odd
  · obtain ⟨D,e,r⟩ := extract_unit (C := C) R even
    exact ⟨D,e,hP.extend u p a b e.F (Or.inl r)⟩
  · let := hasRightDualTensor (X := L) (Y := R)
    obtain ⟨D,e,r⟩ := extract_unit (C := C) (L ⊗ R) odd
    exact ⟨D,e,hP.extend u p a b e.F (Or.inr r)⟩

/-- Local super triviality. The bound on the total number of even and
odd lines is strict and is valid after every further scalar extension. -/
theorem split_of_relation {n : ℕ} (h : HasRelation k X n) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D) (m : ℕ)
      (P : OrthogonalLines (e.F.obj X) m),
      m < n ∧ P.IsSuper (e.F.obj L) ∧ P.total = 𝟙 _ := by
  by_contra bad
  have step (m : ℕ) (hm : m ≤ n) :
      ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D)
        (P : OrthogonalLines (e.F.obj X) m), P.IsSuper (e.F.obj L) := by
    induction m with
    | zero =>
      exact ⟨C,identity C,OrthogonalLines.empty X,fun j => Fin.elim0 j⟩
    | succ m ih =>
      obtain ⟨D,e,P,hP⟩ := ih (by omega)
      have t : P.total ≠ 𝟙 _ := fun z => bad ⟨D,e,m,P,hm,hP,z⟩
      let : HasRightDual (e.F.obj L) :=
        { rightDual := e.F.obj (Lᘁ), exact := mapExactPairing e.F L (Lᘁ) }
      let : HasRightDual (e.F.obj X) :=
        { rightDual := e.F.obj (Xᘁ), exact := mapExactPairing e.F X (Xᘁ) }
      obtain ⟨E,f,Q,hQ⟩ := more_lines (C := D) (u.map e.F) P hP t
      exact ⟨E,e.comp f,Q,hQ⟩
  obtain ⟨D,e,P,_⟩ := step n le_rfl
  exact (h.map e.F).bound D.nonzero P

/-- Deligne's local splitting theorem starting with EGNO's invariant
tensor version of the vanishing Schur functor. -/
theorem split_of_zero_schurPoints {n : ℕ} {W : Type*} [AddCommGroup W]
    [Module k W] [Nontrivial W] (π : Representation k (Equiv.Perm (Fin n)) W)
    (h : ∀ Y : C.obj, ∀ t : schurPoints k π X Y, t = 0) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D) (m : ℕ)
      (P : OrthogonalLines (e.F.obj X) m),
      m < n ∧ P.IsSuper (e.F.obj L) ∧ P.total = 𝟙 _ :=
  split_of_relation (C := C) u (relation_of_zero_schurPoints k π X h)

end SplittingTarget
end CatLib
