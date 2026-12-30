/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:19:28 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.FusionChannels.TensorRecognition

/-! # Full support of the square of a numbered simple -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {n : ℕ} (e : Fin n ≃ SimpleClass C) {t : FusionTable n}
    (h : categoryTable k e = t) (x : Fin n) (full : ∀ i, 0 < t x x i)

/-- If each simple occurs in a product of two simples that each occur
in their own squares, then all grading characters are trivial. -/
theorem categoryTable_unique_pivot_of_products [IsAlgClosed k]
    (table : categoryTable k e = t)
    (cover : ∀ i, ∃ j l, t j j j ≠ 0 ∧ t l l l ≠ 0 ∧ t j l i ≠ 0) :
    Subsingleton (PivotalStructure C) := by
  apply subsingleton_pivotal_of_simple_scalars k
  intro s i
  obtain ⟨i,rfl⟩ := e.surjective i
  let a := fun j => s.simpleScalar k (e j)
  have rel (j l m : Fin n) (nz : t j l m ≠ 0) : a m = a j * a l := by
    have pos : 0 < Module.finrank k ((e m).rep ⟶ (e j).rep ⊗ (e l).rep) := by
      change 0 < categoryTable k e j l m
      rw [table]
      exact Nat.pos_of_ne_zero nz
    obtain ⟨_,hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp pos
    exact s.simpleScalar_tensor k _ _ _ hf
  have one (j) (nz : t j j j ≠ 0) : a j = 1 :=
    mul_left_cancel ((rel j j j nz).symm.trans (mul_one _).symm)
  obtain ⟨j,l,hj,hl,hi⟩ := cover i
  change a i = _
  rw [rel j l i hi,one j hj,one l hl,one_mul]

include h full

/-- A strictly positive square row gives a nonzero channel from every simple. -/
theorem categoryTable_full_square (i : SimpleClass C) :
    ∃ f : i.rep ⟶ (e x).rep ⊗ (e x).rep, f ≠ 0 := by
  obtain ⟨j,rfl⟩ := e.surjective i
  apply (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
  change 0 < categoryTable k e x x j
  rw [h]
  exact full j

theorem categoryTable_unique_pivot [IsAlgClosed k] :
    Subsingleton (PivotalStructure C) :=
  subsingleton_pivotal_of_full_square k (e x) (categoryTable_full_square k e h x full)

end CatLib
