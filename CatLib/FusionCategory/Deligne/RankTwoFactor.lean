/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:21:26 +08:00
-/
module

public import CatLib.FusionCategory.ExactFactorization
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # Rank-two factors read from a numbered fusion rule

The square of a nonunit label detects whether it generates a two-object
fusion subcategory. Its inherited multiplication table and its intersection
with a second such factor are read directly from the ambient table.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    {n : ℕ} [NeZero n] (e : Fin n ≃ SimpleClass C) (a : Fin n) (u : e 0 = fusionUnitClass k)
    (sq : ∀ i, categoryTable k e a a i ≠ 0 → i = 0 ∨ i = a)

/-- The subcategory supported on the unit and the specified label. -/
def twoLabel : ClosedSimpleClasses k C :=
  ofTensorClosed k (fun i => i = e 0 ∨ i = e a) (.inl u.symm) (by
    let := Fintype.ofEquiv _ e
    have h := categoryTable_laws k e
    rw [← u,Equiv.symm_apply_apply] at h
    intro i j l hi hj p
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨l,rfl⟩ := e.surjective l
    simp only [Equiv.apply_eq_iff_eq] at hi hj ⊢
    change categoryTable k e i j l ≠ 0 at p
    rcases hi with rfl|rfl
    · rw [h.leftUnit] at p
      exact (show j = l from by split at p <;> simp_all).symm ▸ hj
    rcases hj with rfl|rfl
    · rw [h.rightUnit] at p
      split at p
      · exact Or.inr (Eq.symm ‹_›)
      · exact False.elim (p rfl)
    exact sq l p)

variable (ne : a ≠ 0)

/-- Number the two labels in unit-first order. -/
def twoNumbering : Fin 2 ≃ SimpleClass (twoLabel k e a u sq).Category := by
  have neq := e.injective.ne ne
  refine Equiv.trans ?_ (twoLabel k e a u sq).simpleEquiv.symm
  exact {
    toFun := fun i => if i = 0 then ⟨e 0,.inl rfl⟩ else ⟨e a,.inr rfl⟩
    invFun := fun i => if i.val = e 0 then 0 else 1
    left_inv := by intro i; fin_cases i <;> simp [neq]
    right_inv := by
      rintro ⟨j,hj⟩
      rcases hj with rfl|rfl <;> simp [neq] }

theorem twoNumbering_apply (i : Fin 2) :
    ((twoLabel k e a u sq).simpleEquiv (twoNumbering k e a u sq ne i)).val =
      e (if i = 0 then 0 else a) := by
  fin_cases i <;> simp [twoNumbering]

theorem twoNumbering_table (i j l : Fin 2) :
    categoryTable k (twoNumbering k e a u sq ne) i j l =
      categoryTable k e (if i = 0 then 0 else a) (if j = 0 then 0 else a)
        (if l = 0 then 0 else a) := by
  unfold categoryTable
  rw [(twoLabel k e a u sq).multiplicity,twoNumbering_apply,twoNumbering_apply,twoNumbering_apply]

theorem twoLabel_exact (b : Fin n) (t : ∀ i, categoryTable k e b b i ≠ 0 → i = 0 ∨ i = b)
    (d : a ≠ b) (cover : ∀ i, ∃ j l, (j = 0 ∨ j = a) ∧ (l = 0 ∨ l = b) ∧
      0 < categoryTable k e j l i) :
    (twoLabel k e a u sq).ExactFactorization (twoLabel k e b u t) := by
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,l,hj,hl,h⟩ := cover i
    exact ⟨e j,e l,hj.imp (congrArg _) (congrArg _),hl.imp (congrArg _) (congrArg _),h⟩
  · intro i hi hj
    rw [← u]
    rcases hi with h|h
    · exact h
    rcases hj with q|q
    · exact q
    exact False.elim (d (e.injective (h.symm.trans q)))

end CatLib.ClosedSimpleClasses
