/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:25:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PermutationDetection
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # A bound on disjoint line summands

If some nonzero element of the permutation algebra in degree n
annihilates X, then X cannot have n independent invertible summands.
This avoids a classification of Schur modules and also works when
the tensor unit is not simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits TensorPermutation
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] {X : C} {n : ℕ}

/-- A family of disjoint invertible summands. -/
structure OrthogonalLines (X : C) (n : ℕ) where
  line : Fin n → C
  inverse : ∀ i, ∃ Y : C, Nonempty (line i ⊗ Y ≅ 𝟙_ C)
  i : ∀ j, line j ⟶ X
  p : ∀ j, X ⟶ line j
  retract : ∀ j, i j ≫ p j = 𝟙 _
  orth : ∀ j l, j ≠ l → i j ≫ p l = 0

namespace OrthogonalLines

/-- Remove the first line. -/
def tail (D : OrthogonalLines X (n+1)) : OrthogonalLines X n where
  line j := D.line j.succ
  inverse j := D.inverse j.succ
  i j := D.i j.succ
  p j := D.p j.succ
  retract j := D.retract j.succ
  orth j l h := D.orth j.succ l.succ (Fin.succ_injective _ |>.ne h)

variable (D : OrthogonalLines X n)

/-- The mutually orthogonal idempotents of the family. -/
def projector (j : Fin n) : X ⟶ X := D.p j ≫ D.i j

omit [MonoidalPreadditive C] in
theorem idem (j : Fin n) : D.projector j ≫ D.projector j = D.projector j := by
  rw [projector,Category.assoc,← Category.assoc (D.i j),D.retract,Category.id_comp]

omit [MonoidalPreadditive C] in
theorem orthogonal (j l : Fin n) (h : j ≠ l) : D.projector j ≫ D.projector l = 0 := by
  rw [projector,projector,Category.assoc,← Category.assoc (D.i j),D.orth j l h,
    zero_comp,comp_zero]

private theorem reflect {A B Y : C} (e : A ⊗ B ≅ 𝟙_ C) (f : Y ⟶ Y) (h : f ▷ A = 0) :
    f = 0 := by
  have z : f ▷ (A ⊗ B) = 0 := by
    apply (cancel_epi (α_ Y A B).hom).mp
    rw [← associator_naturality_left, h]
    simp
  have t : f ▷ (𝟙_ C) = 0 := by
    apply (cancel_epi (Y ◁ e.hom)).mp
    rw [whisker_exchange, z, zero_comp, comp_zero]
  apply (cancel_epi (ρ_ Y).hom).mp
  rw [← rightUnitor_naturality, t, zero_comp, comp_zero]

theorem nonzero (unit : ¬ IsZero (𝟙_ C)) : diagonal X n D.projector ≠ 0 := by
  induction n with
  | zero => exact fun h => unit ((IsZero.iff_id_eq_zero _).mpr h)
  | succ n ih =>
    intro h
    obtain ⟨B,⟨e⟩⟩ := D.inverse 0
    apply ih D.tail
    apply reflect e
    let Z := AlternatingPower.obj X n
    let f := diagonal X n D.tail.projector
    change f ⊗ₘ (D.p 0 ≫ D.i 0) = 0 at h
    have q := congrArg (fun g => (𝟙 Z ⊗ₘ D.i 0) ≫ g ≫ (𝟙 Z ⊗ₘ D.p 0)) h
    change (𝟙 Z ⊗ₘ D.i 0) ≫ (f ⊗ₘ _) ≫ (𝟙 Z ⊗ₘ D.p 0) = _ at q
    rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id,
      Category.assoc,D.retract,Category.comp_id,D.retract,tensorHom_id,zero_comp,comp_zero] at q
    exact q

variable [SymmetricCategory C] (k : Type*) [Field k] [Linear k C]
include D in
theorem faithful_action {ι : Type*} (l : ι ≃ Fin n) (unit : ¬ IsZero (𝟙_ C)) :
    Function.Injective (action k X l) :=
  action_injective k l D.projector D.idem D.orthogonal (D.nonzero unit)

end OrthogonalLines
end CatLib
