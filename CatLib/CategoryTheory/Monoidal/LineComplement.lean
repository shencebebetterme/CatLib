/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:31:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OrthogonalLines
public import CatLib.CategoryTheory.Monoidal.Duality.Retract

/-! # The complementary summand to a family of lines

After splitting off the images of a family of orthogonal projections,
the remaining object is again dualizable. We keep the orthogonality
identities so a further summand can be added to the family.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrthogonalLines
open CategoryTheory MonoidalCategory Limits Preadditive
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {X : C} {n : ℕ} (D : OrthogonalLines X n)

/-- The projection onto the sum of the lines. -/
def total : X ⟶ X := ∑ j, D.projector j

theorem inclusion_total (j : Fin n) : D.i j ≫ D.total = D.i j := by
  rw [total,comp_sum,Finset.sum_eq_single j]
  · rw [projector,← Category.assoc,D.retract,Category.id_comp]
  · intro l _ h
    rw [projector,← Category.assoc,D.orth _ _ h.symm,zero_comp]
  · simp

theorem total_projection (j : Fin n) : D.total ≫ D.p j = D.p j := by
  rw [total,sum_comp,Finset.sum_eq_single j]
  · rw [projector,Category.assoc,D.retract,Category.comp_id]
  · intro l _ h
    rw [projector,Category.assoc,D.orth _ _ h,comp_zero]
  · simp

theorem total_idempotent : D.total ≫ D.total = D.total := by
  conv => lhs; lhs; unfold total
  rw [sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [projector,Category.assoc,D.inclusion_total]

/-- A nonzero dualizable complement, if the lines do not exhaust X. -/
theorem remainder [IsIdempotentComplete C] [HasRightDual X] (h : D.total ≠ 𝟙 X) :
    ∃ (R : C) (_ : HasRightDual R) (p : Retract R X), ¬ IsZero R ∧
      (∀ j, D.i j ≫ p.r = 0) ∧ (∀ j, p.i ≫ D.p j = 0) := by
  have e : (𝟙 X - D.total) ≫ (𝟙 X - D.total) = 𝟙 X - D.total := by
    rw [sub_comp,Category.id_comp,comp_sub,Category.comp_id,D.total_idempotent,
      sub_self,sub_zero]
  obtain ⟨R,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split _ _ e
  let p : Retract R X := ⟨i,r,ir⟩
  refine ⟨R,RetractDuality.rightDual p,p,?_,?_,?_⟩
  · intro z
    apply h
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← ri,z.eq_of_tgt r 0,zero_comp]
  · intro j
    change D.i j ≫ r = 0
    have t : D.i j ≫ (𝟙 X - D.total) = 0 := by
      rw [comp_sub,Category.comp_id,D.inclusion_total,sub_self]
    rw [← ri] at t
    simpa only [Category.assoc,ir,Category.comp_id,zero_comp] using congrArg (· ≫ r) t
  · intro j
    change i ≫ D.p j = 0
    have t : (𝟙 X - D.total) ≫ D.p j = 0 := by
      rw [sub_comp,Category.id_comp,D.total_projection,sub_self]
    rw [← ri] at t
    simpa only [← Category.assoc,ir,Category.id_comp,comp_zero] using congrArg (i ≫ ·) t

/-- No lines have yet been extracted. -/
def empty (X : C) : OrthogonalLines X 0 where
  line := fun j => Fin.elim0 j
  inverse := fun j => Fin.elim0 j
  i := fun j => Fin.elim0 j
  p := fun j => Fin.elim0 j
  retract := fun j => Fin.elim0 j
  orth := fun j => Fin.elim0 j

/-- A strong additive tensor functor carries the lines and projections
to orthogonal lines and projections. -/
def map {E : Type*} [Category* E] [MonoidalCategory E] [Preadditive E]
    (F : C ⥤ E) [F.Monoidal] [F.Additive] : OrthogonalLines (F.obj X) n where
  line j := F.obj (D.line j)
  inverse j := by
    obtain ⟨Y,⟨e⟩⟩ := D.inverse j
    exact ⟨F.obj Y,⟨Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso e ≪≫
      (Functor.Monoidal.εIso F).symm⟩⟩
  i j := F.map (D.i j)
  p j := F.map (D.p j)
  retract j := by rw [← F.map_comp,D.retract,F.map_id]
  orth j l h := by rw [← F.map_comp,D.orth j l h,F.map_zero]

/-- Adjoin one more disjoint line. -/
def cons {L : C} (e : L ⊗ L ≅ 𝟙_ C) (p : Retract L X)
    (a : ∀ j, D.i j ≫ p.r = 0) (b : ∀ j, p.i ≫ D.p j = 0) :
    OrthogonalLines X (n+1) where
  line := Fin.cons L D.line
  inverse := Fin.cases ⟨L,⟨e⟩⟩ D.inverse
  i := Fin.cases p.i D.i
  p := Fin.cases p.r D.p
  retract := Fin.cases p.retract D.retract
  orth j l h := by
    cases j using Fin.cases <;> cases l using Fin.cases
    · exact (h rfl).elim
    · exact b _
    · exact a _
    · exact D.orth _ _ (fun t => h (congrArg Fin.succ t))

end CatLib.OrthogonalLines
