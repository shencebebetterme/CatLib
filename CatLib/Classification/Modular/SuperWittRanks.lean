/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:34:57 +08:00
-/
module

public import CatLib.Classification.Modular.SuperWittCounts
public import CatLib.Classification.Modular.WittExpressionRanks

/-! # Super-Witt classes at a specified rank

The vacuum in the super-Witt group has both rank-three Ising and
rank-four pointed representatives. The two oriented lines of order
three still occur at ranks three and five.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory Witt SuperWitt
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)

theorem generator_at {x : WittGroup ℂ} (h : x ∈ wittAt n) (lo : 2 ≤ n) (hi : n ≤ 5) :
    ∃ i : GeneratorLabel, i.value = x := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨a,e⟩ := WittLabel.of_class lo hi q
  exact ⟨generatorEquiv a,(generatorEquiv_value a).trans e⟩

def superWittAt (n : ℕ) : Set (SuperWittGroup ℂ) := baseChange ℂ '' wittAt n

theorem super_generator_at {x : SuperWittGroup ℂ} (h : x ∈ superWittAt n)
    (lo : 2 ≤ n) (hi : n ≤ 5) : ∃ i : SuperLabel, i.value = x := by
  obtain ⟨y,t,rfl⟩ := h
  obtain ⟨a,rfl⟩ := generator_at t lo hi
  exact ⟨_,SuperLabel.project_value a⟩

theorem mem_superWittAt {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = n) :
    baseChange ℂ m.wittClass ∈ superWittAt n := ⟨_,mem_wittAt m h,rfl⟩

namespace SuperLabel

def Occurs (i : SuperLabel) (n : ℕ) : Prop :=
  match i with
  | .inl (.inl _) => n = 3 ∨ n = 4
  | a => a.lift.Occurs n

instance (i : SuperLabel) (n : ℕ) : Decidable (i.Occurs n) := by
  rcases i with (u|v)|w <;> unfold Occurs <;> infer_instance

theorem occurs_iff (i : SuperLabel) :
    i.Occurs n ↔ ∃ j : GeneratorLabel, j.project = i ∧ j.Occurs n := by
  constructor
  · rcases i with (u|v)|w
    · rintro (rfl|rfl)
      · exact ⟨.inl (.inl 1),rfl,by decide⟩
      exact ⟨.inl (.inl 0),rfl,by decide⟩
    · exact fun h => ⟨_,project_lift (.inl (.inr v)),h⟩
    exact fun h => ⟨_,project_lift (.inr w),h⟩
  rintro ⟨j,rfl,h⟩
  rcases j with ((a|b|c|d)|u|⟨v,b⟩)
  · change n = 3 ∨ n = 4
    simp only [GeneratorLabel.Occurs,GeneratorLabel.rank,FiniteLabel.rank,
      GeneratorLabel.shared,Bool.false_eq_true,false_and,or_false] at h
    split at h <;> omega
  all_goals exact h

include lo hi in
theorem mem_iff (i : SuperLabel) : i.value ∈ superWittAt n ↔ i.Occurs n := by
  rw [occurs_iff]
  constructor
  · rintro ⟨x,h,e⟩
    obtain ⟨j,rfl⟩ := generator_at h lo hi
    exact ⟨j,value_injective ((project_value j).trans e),(j.mem_iff lo hi).mp h⟩
  rintro ⟨j,rfl,h⟩
  exact ⟨_,(j.mem_iff lo hi).mpr h,(project_value j).symm⟩

end SuperLabel

def generatorEquivAt (lo : 2 ≤ n) (hi : n ≤ 5) :
    {i : GeneratorLabel // i.Occurs n} ≃ wittAt n := by
  refine Set.BijOn.equiv GeneratorLabel.value
    ⟨fun i => (i.mem_iff lo hi).mpr,GeneratorLabel.value_injective.injOn,?_⟩
  intro x h
  obtain ⟨a,rfl⟩ := generator_at h lo hi
  exact ⟨a,(a.mem_iff lo hi).mp h,rfl⟩

def superEquivAt (lo : 2 ≤ n) (hi : n ≤ 5) :
    {i : SuperLabel // i.Occurs n} ≃ superWittAt n := by
  refine Set.BijOn.equiv SuperLabel.value
    ⟨fun i => (i.mem_iff lo hi).mpr,SuperLabel.value_injective.injOn,?_⟩
  intro x h
  obtain ⟨a,rfl⟩ := super_generator_at h lo hi
  exact ⟨a,(a.mem_iff lo hi).mp h,rfl⟩

private theorem split_count {A B C : Type} [Finite A] [Finite B] [Finite C]
    (p : A ⊕ B ⊕ C → Prop) :
    Nat.card {i // p i} = Nat.card {a // p (.inl a)} +
      (Nat.card {b // p (.inr (.inl b))} + Nat.card {c // p (.inr (.inr c))}) := by
  rw [Nat.card_congr (Equiv.subtypeSum (p:=p)),Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSum (p:=fun i => p (.inr i))),Nat.card_sum]

/-- The classes with no finite summand and no semion factor. -/
def pureCount (n : ℕ) : ℕ := Nat.card {a : FreeLabel // a.rank = n}

def ordinaryTorsionCount (n : ℕ) : ℕ :=
  Nat.card {a : FiniteLabel // GeneratorLabel.Occurs (.inl a) n}

def superTorsionCount (n : ℕ) : ℕ :=
  Nat.card {a : SuperFiniteLabel // SuperLabel.Occurs (.inl a) n}

private theorem count_torsion {V A B : Type*} [AddCommGroup V] {S : Set V}
    {f : A ⊕ B → V} {P : A → Prop}
    (inj : Function.Injective f) (all : ∀ x ∈ S, ∃ i, f i = x)
    (torsion : ∀ i, IsOfFinAddOrder (f i) ↔ ∃ a, i = .inl a)
    (occurs : ∀ a, f (.inl a) ∈ S ↔ P a) :
    Nat.card {x : S // IsOfFinAddOrder x.val} = Nat.card {a // P a} := by
  let g (a : {a // P a}) : {x : S // IsOfFinAddOrder x.val} :=
    ⟨⟨_,(occurs a.val).mpr a.property⟩,(torsion _).mpr ⟨a.val,rfl⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)).symm
  · intro a b e
    exact Subtype.ext (Sum.inl.inj (inj (congrArg (fun x => x.val.val) e)))
  rintro ⟨⟨x,h⟩,t⟩
  obtain ⟨i,rfl⟩ := all x h
  obtain ⟨a,rfl⟩ := (torsion i).mp t
  exact ⟨⟨a,(occurs a).mp h⟩,rfl⟩

include lo hi

theorem ordinary_torsion_count :
    Nat.card {x : wittAt n // IsOfFinAddOrder x.val} = ordinaryTorsionCount n :=
  count_torsion GeneratorLabel.value_injective (fun _ h => generator_at h lo hi)
    GeneratorLabel.finite_iff (fun a => GeneratorLabel.mem_iff (.inl a) lo hi)

theorem super_torsion_count :
    Nat.card {x : superWittAt n // IsOfFinAddOrder x.val} = superTorsionCount n :=
  count_torsion SuperLabel.value_injective (fun _ h => super_generator_at h lo hi)
    SuperLabel.finite_iff (fun a => SuperLabel.mem_iff lo hi (.inl a))

theorem ordinary_split : Nat.card (wittAt n) =
    ordinaryTorsionCount n + (pureCount n + if n = 4 then 8 else 0) := by
  let := freeIndex_finite
  rw [← Nat.card_congr (generatorEquivAt lo hi),
    split_count (fun i : GeneratorLabel => i.Occurs n),ordinaryTorsionCount,pureCount]
  have c : Nat.card {_a : FibLetter × Bool // 4 = n} = if n = 4 then 8 else 0 := by
    rw [Nat.card_eq_fintype_card]
    interval_cases n <;> decide
  simp only [GeneratorLabel.Occurs,GeneratorLabel.rank,GeneratorLabel.shared,
    Bool.false_eq_true,false_and,or_false,c]

theorem super_split : Nat.card (superWittAt n) =
    superTorsionCount n + (pureCount n + if n = 4 then 4 else 0) := by
  let := freeIndex_finite
  rw [← Nat.card_congr (superEquivAt lo hi),
    split_count (fun i : SuperLabel => i.Occurs n),superTorsionCount,pureCount]
  have c : Nat.card {_a : FibLetter // 4 = n} = if n = 4 then 4 else 0 := by
    rw [Nat.card_eq_fintype_card]
    interval_cases n <;> decide
  simp only [SuperLabel.Occurs,SuperLabel.lift,GeneratorLabel.Occurs,
    GeneratorLabel.rank,GeneratorLabel.shared,Bool.false_eq_true,false_and,or_false,c]

omit lo hi in
theorem torsion_counts_by_rank :
    (ordinaryTorsionCount 2,ordinaryTorsionCount 3,ordinaryTorsionCount 4,ordinaryTorsionCount 5) =
      (2,10,8,4) ∧
    (superTorsionCount 2,superTorsionCount 3,superTorsionCount 4,superTorsionCount 5) =
      (1,3,1,4) := by
  simp only [ordinaryTorsionCount,superTorsionCount,Nat.card_eq_fintype_card]
  decide +kernel

omit lo hi in
theorem super_counts_by_rank :
    Nat.card (superWittAt 2) = 5 ∧ Nat.card (superWittAt 3) = 9 ∧
    Nat.card (superWittAt 4) = 19 ∧ Nat.card (superWittAt 5) = 20 := by
  have a := witt_counts_by_rank
  have b := torsion_counts_by_rank
  rw [ordinary_split le_rfl (by decide),ordinary_split (by decide : 2 ≤ 3) (by decide),
    ordinary_split (by decide : 2 ≤ 4) (by decide),ordinary_split (by decide : 2 ≤ 5) le_rfl] at a
  rw [super_split le_rfl (by decide),super_split (by decide : 2 ≤ 3) (by decide),
    super_split (by decide : 2 ≤ 4) (by decide),super_split (by decide : 2 ≤ 5) le_rfl]
  simp only [Prod.mk.injEq] at b
  norm_num at a ⊢
  omega

end CatLib.LowRankModular
