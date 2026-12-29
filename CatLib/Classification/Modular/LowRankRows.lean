/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:11:17 +08:00
-/
module

public import CatLib.Classification.Modular.Grothendieck
public import CatLib.Classification.Modular.RuleClasses
public import CatLib.FusionCategory.MugerRule
public import CatLib.FusionCategory.MugerRank

/-!
# All modular fusion rules in ranks two through five

A nontrivial Müger factorization at rank four has two rank-two factors.
Multiplication of their tables gives the Klein rule, Fibonacci times cyclic,
and the Fibonacci square. The latter two complete the prime list.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

def two : Fin 2 → PrimeModularRule := ![.cyclicTwo,.fibonacci]

def three : Fin 3 → PrimeModularRule := ![.cyclicThree,.ising,.adjointFive]

def four : Fin 5 → RankFour.Model :=
  ![.cyclicFour,.kleinFour,.adjointSU2Level7,.fibonacciTimesC2,.fibonacciSquared]

def five : Fin 4 → PrimeModularRule :=
  ![.cyclicFive,.suTwoFour,.adjointNine,.adjointThreeFour]

/-- Number of distinct fusion rules in each rank in the list. -/
def size : ℕ → ℕ
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 4
  | _ => 0

/-- These entries retain the numbering of the original catalogs. -/
def rows : (n : ℕ) → Fin (size n) → Entry
  | 0 => Fin.elim0
  | 1 => Fin.elim0
  | 2 => fun i => (two i).entry
  | 3 => fun i => (three i).entry
  | 4 => fun i => .ofLaws (four i).table_laws
  | 5 => fun i => (five i).entry
  | _+6 => Fin.elim0

variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)

include lo hi in
theorem rank : ∀ i, (rows n i).rank = n := by
  interval_cases n <;> decide

include lo hi in
theorem separated : Entry.Separated (rows n) := by
  intro i j h
  interval_cases n
  · exact (show ∀ a b, two a = two b → a = b by decide) i j
      (PrimeModularRule.eq_of_relabels (a := two i) (b := two j) h)
  · exact (show ∀ a b, three a = three b → a = b by decide) i j
      (PrimeModularRule.eq_of_relabels (a := three i) (b := three j) h)
  · exact (show ∀ a b, four a = four b → a = b by decide) i j
      (RankFour.Model.eq_of_table_isomorphic (m := four i) (n := four j) h)
  · exact (show ∀ a b, five a = five b → a = b by decide) i j
      (PrimeModularRule.eq_of_relabels (a := five i) (b := five j) h)

/-- Every entry of the prime catalog occurs. -/
theorem prime_row (a : PrimeModularRule) : ∃ i, rows a.entry.rank i = a.entry := by
  cases a
  · exact ⟨(1 : Fin 2),rfl⟩
  · exact ⟨(0 : Fin 2),rfl⟩
  · exact ⟨(0 : Fin 3),rfl⟩
  · exact ⟨(1 : Fin 3),rfl⟩
  · exact ⟨(2 : Fin 3),rfl⟩
  · exact ⟨(0 : Fin 5),rfl⟩
  · exact ⟨(1 : Fin 5),rfl⟩
  · exact ⟨(2 : Fin 5),rfl⟩
  · exact ⟨(0 : Fin 4),rfl⟩
  · exact ⟨(1 : Fin 4),rfl⟩
  · exact ⟨(2 : Fin 4),rfl⟩
  · exact ⟨(3 : Fin 4),rfl⟩

/-- All products of the two rank-two tables in the rank-four catalog. -/
theorem product_row (i j : Fin 2) :
    ∃ l : Fin 5, (l = 1 ∨ l = 3 ∨ l = 4) ∧ Relabels
    (product (rows 2 i).table (rows 2 j).table) (rows 4 l).table := by
  let e : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv
  let f := e.trans (Equiv.swap 2 3)
  fin_cases i <;> fin_cases j
  · exact ⟨1,by decide,e,by decide +kernel⟩
  · exact ⟨3,by decide,(Equiv.prodComm _ _).trans f,by decide +kernel⟩
  · exact ⟨3,by decide,f,by decide +kernel⟩
  · exact ⟨4,by decide,e,by decide +kernel⟩

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C}

abbrev PrimeEntry (n : ℕ) := {a : PrimeModularRule // a.entry.rank = n}

include lo hi in
theorem prime_entry (p : r.IsPrimeModular ℂ) (h : Nat.card (SimpleClass C) = n) :
    ∃ a : PrimeEntry n, Relabels (categoryRule ℂ C) a.val.entry.table := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨a,t⟩ := p.isStandardRule
    (by rw [← Nat.card_eq_fintype_card,h]; exact lo)
    (by rw [← Nat.card_eq_fintype_card,h]; exact hi)
  exact ⟨⟨a,((Nat.card_congr t.choose).trans (Nat.card_fin _)).symm.trans h⟩,t⟩

include lo hi in
theorem prime_cover (p : r.IsPrimeModular ℂ) (h : Nat.card (SimpleClass C) = n) :
    ∃ i, Relabels (categoryRule ℂ C) (rows n i).table := by
  obtain ⟨⟨a,e⟩,t⟩ := prime_entry lo hi p h
  rw [← e]
  obtain ⟨i,hi⟩ := prime_row a
  exact ⟨i,by rw [hi]; exact t⟩

theorem two_cover (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = 2) :
    ∃ i, Relabels (categoryRule ℂ C) (rows 2 i).table :=
  prime_cover le_rfl (by decide)
    (RibbonStructure.isPrimeModular_of_prime_rank m (by rw [h]; decide)) h

/-- All possibilities for a proper nontrivial modular factorization. -/
theorem factor_cover (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = 4)
    (S : ClosedSimpleClasses ℂ C) (hs : (r.pullback S.property.ι).IsModular ℂ)
    (a : S ≠ ClosedSimpleClasses.trivial ℂ) (b : S ≠ ⊤) :
    ∃ i : Fin 5, (i = 1 ∨ i = 3 ∨ i = 4) ∧ Relabels (categoryRule ℂ C) (rows 4 i).table := by
  let := SimpleClass.fintype ℂ C
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  let := BraidedFusionCategory.ofExisting ℂ S.centralizer.Category
  obtain ⟨e,lt,lt'⟩ := S.rank_factors hs a b
  rw [h] at e lt lt'
  have two : Nat.card (SimpleClass S.Category) = 2 := by
    interval_cases Nat.card (SimpleClass S.Category) <;> omega
  rw [two] at e
  have two' : Nat.card (SimpleClass S.centralizer.Category) = 2 := by omega
  obtain ⟨i,hi⟩ := two_cover hs two
  obtain ⟨j,hj⟩ := two_cover (S.modular_centralizer r m hs) two'
  obtain ⟨l,hl,w⟩ := product_row i j
  have nd := (r.pullback S.property.ι).isMugerNondegenerate_of_isModular ℂ hs
  exact ⟨l,hl,(S.relabels_product nd).trans ((hi.product hj).trans w)⟩

theorem nonprime_cover (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = 4)
    (p : ¬ r.IsPrimeModular ℂ) :
    ∃ i : Fin 5, (i = 1 ∨ i = 3 ∨ i = 4) ∧ Relabels (categoryRule ℂ C) (rows 4 i).table := by
  let := SimpleClass.fintype ℂ C
  by_contra hn
  apply p
  refine ⟨m,fun S hs => ?_⟩
  by_contra! bad
  exact hn (factor_cover m h S hs bad.1 bad.2)

include lo hi in
/-- Every modular category in the range has one of the listed fusion rules. -/
theorem cover (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = n) :
    ∃ i, Relabels (categoryRule ℂ C) (rows n i).table := by
  by_cases p : r.IsPrimeModular ℂ
  · exact prime_cover lo hi p h
  have eq : n = 4 := by
    by_contra ne
    have hp : Nat.Prime n := by interval_cases n <;> first | decide | contradiction
    exact p (RibbonStructure.isPrimeModular_of_prime_rank m (by rwa [h]))
  rw [eq] at h ⊢
  obtain ⟨i,_,w⟩ := nonprime_cover m h p
  exact ⟨i,w⟩

include lo hi in
theorem unique (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = n) :
    ∃! i, Relabels (categoryRule ℂ C) (rows n i).table := by
  obtain ⟨i,t⟩ := cover lo hi m h
  exact ⟨i,t,fun j u => separated lo hi _ _ (u.symm.trans t)⟩

include lo hi in
theorem model_cover (P : ModularRankModel n) :
    ∃ i, Relabels (categoryRule ℂ P.carrier) (rows n i).table :=
  cover lo hi (r := P.twist) P.modular.modular
    ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _))

end CatLib.LowRankModular
