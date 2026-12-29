/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:45:15 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Rank
public import CatLib.FusionCategory.Grothendieck.FusionRing
public import CatLib.CategoryTheory.Semisimple.TensorClass

/-! # Multiplicities of equivariant induction

The Gram matrix of induction counts group elements carrying one simple
class to another. If the action fixes the simple classes and has order
at most three, the induced objects therefore have disjoint supports and
all their multiplicities are one.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {G C : Type*}
  [Group G] [Fintype G] [Category* C] [FusionCategory k C]
  [CategoricalGroupAction G C] [TensorGroupAction k G C] [NeZero (Fintype.card G : k)]
local notation "E" => EquivariantObject G C

/-- Rows are simples in the original category and columns are simples
in the equivariantization. -/
def carrierMatrix (i : SimpleClass C) (j : SimpleClass E) : ℕ :=
  Module.finrank k (i.rep ⟶ j.rep.obj)

/-- Frobenius reciprocity identifies the induction Gram matrix with the
sum of the permutation matrices of the action on simples. -/
theorem inductionGram [Fintype (SimpleClass E)] (i l : SimpleClass C) :
    ∑ j : SimpleClass E, carrierMatrix k i j * carrierMatrix k l j =
      ∑ g : G, Module.finrank k (i.rep ⟶ (act C g).obj l.rep) := by
  have eq := hom_finrank_map_eq_sum_simples k (𝟭 E)
    ((induction G C).obj l.rep) ((induction G C).obj i.rep)
  simp only [Functor.id_obj,hom_induction_finrank k,induction_hom_finrank k,
    ← simple_hom_finrank_swap k i.rep] at eq
  change Module.finrank k (i.rep ⟶ ⨁ orbit G l.rep) = _ at eq
  rw [Semisimple.finrank_hom_biproduct_eq_sum] at eq
  exact eq.symm

private theorem count {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (m : I → J → ℕ) {n : ℕ} (small : n ≤ 3)
    (gram : ∀ i l, ∑ j, m i j * m l j = if i = l then n else 0) :
    n * Fintype.card I ≤ Fintype.card J := by
  have col (j : J) : ∑ i, m i j * m i j ≤ 1 := by
    by_cases hit : ∃ i, m i j ≠ 0
    · obtain ⟨i,hi⟩ := hit
      have entry (l : I) : m i j * m l j ≤ if i = l then n else 0 := by
        rw [← gram]
        exact Finset.single_le_sum (f := fun j => m i j * m l j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · have h := entry i
        rw [ite_eq_left rfl] at h
        by_cases l : m i j ≤ 1
        · simpa using Nat.mul_le_mul l l
        · have := Nat.mul_le_mul (show 2 ≤ m i j by omega) (show 2 ≤ m i j by omega)
          omega
      · intro l _ ne
        have h := entry l
        rw [ite_eq_right (Ne.symm ne)] at h
        rw [(Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)).resolve_left hi, zero_mul]
    · push Not at hit
      simp [hit]
  calc
    _ = ∑ i : I, ∑ j, m i j * m i j := by simp [gram,mul_comm]
    _ ≤ ∑ _ : J, 1 := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun j _ => col j
    _ = _ := by simp

/-- For groups of order at most three, a trivial action on isomorphism
classes of simples attains the general upper bound on rank. -/
theorem rank_eq_of_fixes_simples (small : Fintype.card G ≤ 3)
    (fixed : ∀ g : G, ∀ i : SimpleClass C, Nonempty ((act C g).obj i.rep ≅ i.rep)) :
    Nat.card (SimpleClass E) = Fintype.card G * Nat.card (SimpleClass C) := by
  refine le_antisymm (rank_le k G C) ?_
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k E
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply count (carrierMatrix k (G := G) (C := C)) small
  intro i l
  rw [inductionGram k (G := G)]
  have h (g : G) : Module.finrank k (i.rep ⟶ (act C g).obj l.rep) =
      if i = l then 1 else 0 := by
    rw [(Linear.homCongr k (Iso.refl _) (fixed g l).some).finrank_eq,
      simpleClass_hom_finrank]
  by_cases e : i = l <;> simp [h,e]

end CatLib.EquivariantObject
