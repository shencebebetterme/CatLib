/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:27:58 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.InductionGram
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import CatLib.FusionCategory.Pointed.Braided.UnitAction

/-! # The orbit calculation for a group of order six

The carrier row at a fixed simple has squared norm six, so uses at least
three columns. Two such rows cannot coexist at rank five. A free action
of the rotation subgroup on the three nonunit lines leaves one orbit,
whose induction row has squared norm two.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Count
variable {J : Type*} [Fintype J]
private def block (u : J → ℕ) := univ.filter fun i => u i ≠ 0

omit [Fintype J] in
private theorem row_card (u : J → ℕ) (s : Finset J) (b : ∀ i ∈ s, u i ≤ 1) :
    (s.filter fun i => u i ≠ 0).card = ∑ i ∈ s, u i * u i := by
  rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i hi
  have ub := b i hi
  rcases (show u i = 0 ∨ u i = 1 from by omega) with z|z <;> simp [z]

omit [Fintype J] in
private theorem small_row (u : J → ℕ) (s : Finset J) (norm : ∑ i ∈ s, u i * u i = 2) :
    (s.filter fun i => u i ≠ 0).card = 2 := by
  refine (row_card u s ?_).trans norm
  intro i hi
  have le := single_le_sum (f := fun j => u j * u j) (fun _ _ => Nat.zero_le _) hi
  nlinarith

private theorem six_row (u : J → ℕ) (norm : ∑ i, u i * u i = 6) :
    (block u).card = 3 ∨ (block u).card = 6 ∧ ∀ i, u i ≤ 1 := by
  by_cases all : ∀ i, u i ≤ 1
  · exact Or.inr ⟨(row_card u univ (fun i _ => all i)).trans norm,all⟩
  push Not at all
  obtain ⟨a,h⟩ := all
  have rest : ∑ i ∈ univ.erase a, u i * u i = 2 := by
    rw [← sum_erase_add _ _ (mem_univ a)] at norm
    have two : u a = 2 := by nlinarith [Nat.zero_le (∑ i ∈ univ.erase a, u i * u i)]
    rw [two] at norm
    omega
  have ha : a ∈ block u := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have r := small_row u _ rest
  rw [filter_erase] at r
  change ((block u).erase a).card = 2 at r
  rw [card_erase_of_mem ha] at r
  exact Or.inl (by omega)

private theorem disjoint_rows (u v : J → ℕ) (cross : ∑ i, u i * v i = 0) :
    Disjoint (block u) (block v) := by
  apply disjoint_left.mpr
  intro i a b
  have le := single_le_sum (f := fun j => u j * v j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (mul_ne_zero (mem_filter.mp a).2 (mem_filter.mp b).2) (Nat.eq_zero_of_le_zero (le.trans cross.le))

private theorem two_fixed (u v : J → ℕ) (a : ∑ i, u i * u i = 6)
    (b : ∑ i, v i * v i = 6) (c : ∑ i, u i * v i = 0) : 6 ≤ Fintype.card J := by
  have le := card_le_univ (block u ∪ block v)
  rw [card_union_of_disjoint (disjoint_rows u v c)] at le
  rcases six_row u a with h | ⟨h,_⟩ <;> rcases six_row v b with j | ⟨j,_⟩ <;> omega

private theorem rank_five (u v : J → ℕ) (a : ∑ i, u i * u i = 6) (big : ∃ i, 1 < u i)
    (b : ∑ i, v i * v i = 2) (c : ∑ i, u i * v i = 0)
    (full : ∀ i, u i ≠ 0 ∨ v i ≠ 0) : Fintype.card J = 5 := by
  have all : block u ∪ block v = univ := by ext i; simp [block, full i]
  obtain ⟨i,hi⟩ := big
  have u3 := (six_row u a).resolve_right (fun h => hi.not_ge (h.2 i))
  have v2 : (block v).card = 2 := small_row v univ b
  rw [← card_univ, ← all, card_union_of_disjoint (disjoint_rows u v c),u3,v2]

end Count

variable {G C : Type*} [Group G] [Fintype G] [Category* C] [FusionCategory ℂ C]
    [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] [NeZero (Fintype.card G : ℂ)]
local notation "E" => EquivariantObject G C
local notation "m" => carrierMatrix ℂ (G := G) (C := C)

section

theorem inductionGram_moved [Fintype (SimpleClass E)] (i j : SimpleClass C) (f : G → SimpleClass C)
    (h : ∀ g, Nonempty ((act C g).obj j.rep ≅ (f g).rep)) :
    ∑ l : SimpleClass E, m i l * m j l = ∑ g : G, if i = f g then 1 else 0 := by
  rw [inductionGram ℂ (G := G) (C := C) i j]
  apply Finset.sum_congr rfl
  intro g _
  rw [(Linear.homCongr ℂ (Iso.refl _) (h g).some).finrank_eq,simpleClass_hom_finrank]

theorem inductionGram_fixed [Fintype (SimpleClass E)] (card : Fintype.card G = 6) (i j : SimpleClass C)
    (h : ∀ g : G, Nonempty ((act C g).obj j.rep ≅ j.rep)) :
    ∑ l : SimpleClass E, m i l * m j l = if i = j then 6 else 0 := by
  rw [inductionGram_moved i j (fun _ => j) h]
  by_cases same : i = j <;> simp [same,card]

end

/-- At rank five a six-element group action can fix only the unit simple. -/
theorem fixed_eq_unit_of_order_six (card : Fintype.card G = 6)
    (rank : Nat.card (SimpleClass E) = 5) (x : SimpleClass C)
    (h : ∀ g : G, Nonempty ((act C g).obj x.rep ≅ x.rep)) : x = fusionUnitClass ℂ := by
  let := SimpleClass.fintype ℂ E
  by_contra ne
  let u := fusionUnitClass (C := C) ℂ
  let e := fusionUnitClassRepIso (C := C) ℂ
  have unit (g : G) : Nonempty ((act C g).obj u.rep ≅ u.rep) :=
    ⟨(act C g).mapIso e ≪≫ (Functor.Monoidal.εIso _).symm ≪≫ e.symm⟩
  have bd := two_fixed (m x) (m u)
    ((inductionGram_fixed card x x h).trans (ite_eq_left rfl))
    ((inductionGram_fixed card u u unit).trans (ite_eq_left rfl))
    ((inductionGram_fixed card x u unit).trans (ite_eq_right ne))
  rw [← Nat.card_eq_fintype_card,rank] at bd
  omega

/-- Conversely two orbits, with a non-linear constituent at the unit
and a two-element stabilizer on the other orbit, give rank five. -/
theorem rank_of_two_orbits_six (card : Fintype.card G = 6) (x : SimpleClass C)
    (ne : x ≠ fusionUnitClass ℂ)
    (big : ∃ l : SimpleClass E, 1 < m (fusionUnitClass ℂ) l)
    (f : G → SimpleClass C) (acts : ∀ g, Nonempty ((act C g).obj x.rep ≅ (f g).rep))
    (stab : (∑ g, if x = f g then (1 : ℕ) else 0) = 2)
    (orbit : ∀ i : SimpleClass C, i = fusionUnitClass ℂ ∨ ∃ g, i = f g) :
    Nat.card (SimpleClass E) = 5 := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ E
  let u := fusionUnitClass (C := C) ℂ
  let e := fusionUnitClassRepIso (C := C) ℂ
  have unit (g : G) : Nonempty ((act C g).obj u.rep ≅ u.rep) :=
    ⟨(act C g).mapIso e ≪≫ (Functor.Monoidal.εIso _).symm ≪≫ e.symm⟩
  have cross : ∑ l, m u l * m x l = 0 := by
    simp_rw [mul_comm (m u _)]
    exact (inductionGram_fixed card x u unit).trans (ite_eq_right ne)
  rw [Nat.card_eq_fintype_card]
  refine rank_five (m u) (m x)
    ((inductionGram_fixed card u u unit).trans (ite_eq_left rfl)) big
    ((inductionGram_moved x x f acts).trans stab) cross ?_
  intro l
  by_contra! zeros
  have vanish (i : SimpleClass C) : Module.finrank ℂ (i.rep ⟶ l.rep.obj) = 0 := by
    rcases orbit i with rfl|⟨g,rfl⟩
    · exact zeros.1
    rw [(Linear.homCongr ℂ (acts g).some.symm (Iso.refl _)).finrank_eq,
      finrank_hom_act_obj]
    exact zeros.2
  have pos := fusionFPDim_rep_pos ℂ l
  rw [← fpDim_forget, fusionFPDim_sum_simples] at pos
  simp [vanish] at pos

end CatLib.EquivariantObject
