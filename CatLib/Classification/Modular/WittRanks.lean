/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:39:03 +08:00
-/
module

public import CatLib.Classification.Modular.WittCounts

/-! # Witt classes at each rank and the overlap between ranks

Ranks two, three, four and five give respectively 6, 16, 30 and 20
different elements of the Witt group. Among those four ranks only
three and five overlap, in the two oriented lines of order three.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory ModularRankModel LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Classes represented by complex modular categories of exactly rank n. -/
def wittAt (n : ℕ) : Set (WittGroup ℂ) := Set.range (BraidedClasses.witt.{1} (n := n))

variable {n : ℕ}

theorem mem_wittAt_iff {w : WittGroup ℂ} :
    w ∈ wittAt n ↔ ∃ P : ModularRankModel.{1} n, P.wittClass = w := by
  constructor
  · rintro ⟨q,rfl⟩
    refine Quotient.inductionOn q ?_
    intro P
    exact ⟨P,rfl⟩
  exact fun ⟨P,e⟩ => ⟨Quotient.mk _ P,e⟩

/-- Arbitrary category universes give the same image in the Witt group. -/
theorem mem_wittAt {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = n) :
    m.wittClass ∈ wittAt n :=
  ⟨braidedClassOf m h,BraidedClasses.witt_braidedClassOf m h⟩

private theorem count {I : Type} [Finite I] (p : 0 < Nat.card (MinimalClass n))
    (f : I → Nonminimal n) (inj : Function.Injective (fun i => (f i).val.witt))
    (sep : ∀ (i : I) (x : MinimalClass n), (f i).val.witt ≠ x.val.witt)
    (cover : ∀ u : Nonminimal n, ∃ i, (f i).val.witt = u.val.witt) :
    Nat.card (wittAt n) = Nat.card (MinimalClass n) + Nat.card I := by
  let g : MinimalClass n ⊕ I → wittAt n :=
    Sum.elim (fun x => ⟨x.val.witt,x.val,rfl⟩) (fun i => ⟨(f i).val.witt,(f i).val,rfl⟩)
  have b : Function.Bijective g := by
    constructor
    · rintro (x|i) (y|j) h
      · exact congrArg Sum.inl (BraidedClasses.witt_injective (congrArg Subtype.val h))
      · exact (sep j x (congrArg Subtype.val h.symm)).elim
      · exact (sep i y (congrArg Subtype.val h)).elim
      exact congrArg Sum.inr (inj (congrArg Subtype.val h))
    · rintro ⟨_,q,rfl⟩
      by_cases a : q.anisotropic
      · exact ⟨.inl ⟨q,a⟩,rfl⟩
      obtain ⟨i,e⟩ := cover ⟨q,a⟩
      exact ⟨.inr i,Subtype.ext e⟩
  have : Finite (MinimalClass n) := (Nat.card_pos_iff.mp p).2
  exact (Nat.card_congr (Equiv.ofBijective g b).symm).trans Nat.card_sum

private theorem count_small (h : n = 2 ∨ n = 3) (p : 0 < Nat.card (MinimalClass n)) :
    Nat.card (wittAt n) = Nat.card (MinimalClass n) := by
  have eq := count (I := Empty) p Empty.elim (fun i => i.elim) (fun i => i.elim)
    (fun u => ((no_proper h).false u).elim)
  simpa using eq

namespace Five

def sample (i : Fin 2) : Nonminimal 5 := nonminimalClasses.symm (i,false)

theorem sample_witt (i : Fin 2) : (sample i).val.witt = Three.value i := by
  rw [witt,sample,Equiv.apply_symm_apply]

theorem separate (i : Fin 2) (x : MinimalClass 5) : (sample i).val.witt ≠ x.val.witt := by
  rw [sample_witt,← pointedThree_witt]
  intro eq
  exact (by decide : (3 : ℕ) ≠ 5)
    (BraidedClasses.rank_eq_of_witt (pointedThree i).property x.property eq)

end Five

theorem witt_counts_by_rank :
    Nat.card (wittAt 2) = 6 ∧ Nat.card (wittAt 3) = 16 ∧
    Nat.card (wittAt 4) = 30 ∧ Nat.card (wittAt 5) = 20 := by
  obtain ⟨a,b,c,d⟩ := minimal_counts
  refine ⟨(count_small (.inl rfl) (by rw [a]; decide)).trans a,
    (count_small (.inr rfl) (by rw [b]; decide)).trans b,?_,?_⟩
  · have eq := count (n := 4) (by rw [c]; decide) (fun _ : Unit => Four.pointed false)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ x => by
        rw [Four.witt]; exact (minimal_ne_zero (by decide) x).symm)
      (fun u => ⟨(),by rw [Four.witt,Four.witt]⟩)
    rw [eq,c]
    simp
  · have eq := count (n := 5) (by rw [d]; decide) Five.sample (by
      intro i j h
      change (Five.sample i).val.witt = (Five.sample j).val.witt at h
      rw [Five.sample_witt,Five.sample_witt] at h
      exact Three.value_injective h) Five.separate (fun u =>
        ⟨(Five.nonminimalClasses u).1,(Five.sample_witt _).trans (Five.witt u).symm⟩)
    rw [eq,d,Nat.card_fin]

theorem witt_zero_iff {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 5) (q : BraidedClasses.{1} k) :
    q.witt = 0 ↔ k = 4 ∧ ¬ q.anisotropic := by
  refine Quotient.inductionOn q ?_
  intro P
  have m : P.twist.IsModular ℂ := P.modular.modular
  have e := m.wittClass_eq_zero_iff (P.rank_eq.le.trans hi)
  rw [P.rank_eq,or_iff_right (by omega)] at e
  exact e

private theorem nonminimal_rank {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 5) (q : Nonminimal k) :
    k = 4 ∨ k = 5 := by
  by_contra! h
  exact (no_proper (n := k) (by omega)).false q

/-- For unequal ranks in increasing order, the overlap consists exactly
of the two oriented lines shared by ranks three and five. -/
theorem common_witt_iff {k : ℕ} (lo : 2 ≤ n) (lt : n < k) (hi : k ≤ 5)
    {w : WittGroup ℂ} :
    w ∈ wittAt n ∧ w ∈ wittAt k ↔
      n = 3 ∧ k = 5 ∧ ∃ i, Three.value i = w := by
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,e⟩⟩
    have a : x.anisotropic := by
      by_contra bad
      have r := nonminimal_rank lo (lt.le.trans hi) ⟨x,bad⟩
      have z := (witt_zero_iff lo (lt.le.trans hi) x).mpr ⟨by omega,bad⟩
      have s := ((witt_zero_iff (by omega) hi y).mp (e.trans z)).1
      omega
    have b : ¬ y.anisotropic := fun t =>
      lt.ne (BraidedClasses.rank_eq_of_witt a t e.symm)
    rcases nonminimal_rank (by omega) hi ⟨y,b⟩ with rfl|rfl
    · exact (minimal_ne_zero lo ⟨x,a⟩ (e.symm.trans (Four.witt ⟨y,b⟩))).elim
    let u : Nonminimal 5 := ⟨y,b⟩
    let i := (Five.nonminimalClasses u).1
    have eq : Three.value i = x.witt := (Five.witt u).symm.trans e
    exact ⟨BraidedClasses.rank_eq_of_witt a (pointedThree i).property
      (eq.symm.trans (pointedThree_witt i).symm),rfl,i,eq⟩
  · rintro ⟨rfl,rfl,i,rfl⟩
    exact ⟨⟨_,pointedThree_witt i⟩,⟨_,Five.sample_witt i⟩⟩

end CatLib.LowRankModular
