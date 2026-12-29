/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:56:46 +08:00
-/
module

public import CatLib.Classification.Modular.PrimeModelCounts

/-! # The prime part of each low-rank modular classification -/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionTable PrimeModularRule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The prime models of rank `n`, before identifying equivalent categories. -/
abbrev PrimeModel (n : ℕ) := {P : ModularRankModel.{1} n // P.twist.IsPrimeModular ℂ}

def primeRibbonSetoid (n : ℕ) : Setoid (PrimeModel n) :=
  (ModularRankModel.ribbonSetoid n).comap Subtype.val

def primeBraidedSetoid (n : ℕ) : Setoid (PrimeModel n) :=
  (ModularRankModel.underlyingBraidedSetoid n).comap Subtype.val

def primeRankCounts (n : ℕ) : ℕ × ℕ :=
  (Nat.card (Quotient (primeBraidedSetoid n)),Nat.card (Quotient (primeRibbonSetoid n)))


variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)

def ofPrimeEntry (a : PrimeEntry n) (P : Model a.val) : PrimeModel n :=
  ⟨ModularRankModel.ofRow (fun x : PrimeEntry n => x.val.entry) (fun x => x.property) a
    ⟨P.toRibbonRealization,P.prime.1⟩,P.prime⟩

include lo hi in
theorem prime_entry_cover (P : PrimeModel n) :
    ∃ a Q, (primeRibbonSetoid n).r (ofPrimeEntry a Q) P := by
  have rank := (Nat.card_congr P.val.numbering.symm).trans (Nat.card_fin _)
  obtain ⟨a,t⟩ := prime_entry lo hi P.property rank
  exact ⟨a,Model.ofRule a.val P.property t.symm,
    RibbonStructure.EquivalentOver.refl ℂ P.val.twist⟩

theorem prime_entry_eq {a b : PrimeEntry n} {P : Model a.val} {Q : Model b.val}
    (E : LinearBraidedEquivalence ℂ P.C Q.C) : a = b :=
  Subtype.ext (eq_of_relabels (Entry.relabels_of_braided P.toBraidedRealization
    Q.toBraidedRealization E))

def primeRibbonClasses :
    Quotient (primeRibbonSetoid n) ≃ Σ a : PrimeEntry n, Quotient (Model.ribbonSetoid a.val) := by
  refine quotientEquivSigma _ _ ofPrimeEntry (fun _ _ _ => Iff.rfl) ?_ (prime_entry_cover lo hi)
  rintro a b P Q ⟨E,_⟩
  exact prime_entry_eq (P := P) (Q := Q) E

def primeBraidedClasses :
    Quotient (primeBraidedSetoid n) ≃ Σ a : PrimeEntry n, Quotient (Model.braidedSetoid a.val) := by
  apply quotientEquivSigma _ _ ofPrimeEntry (fun _ _ _ => Iff.rfl)
  · rintro a b P Q ⟨E⟩
    exact prime_entry_eq (P := P) (Q := Q) E
  · intro P
    obtain ⟨a,Q,E,_⟩ := prime_entry_cover lo hi P
    exact ⟨a,Q,⟨E⟩⟩

include lo hi in
theorem primeRankCounts_eq_sum :
    primeRankCounts n = ∑ a : PrimeEntry n, primeCounts a.val := by
  apply Prod.ext
  · let : ∀ a : PrimeEntry n, Finite (Quotient (Model.braidedSetoid a.val)) := fun a =>
      finite_braided_quotient_of_rank_le (n := n) (fun P : Model a.val => P.C)
        (fun P => (P.rank.trans a.property).le)
    rw [Prod.fst_sum]
    exact (Nat.card_congr (primeBraidedClasses lo hi)).trans Nat.card_sigma
  · let : ∀ a : PrimeEntry n, Finite (Quotient (Model.ribbonSetoid a.val)) := fun a =>
      finite_ribbon_quotient_of_rank_le (n := n) (C := fun P : Model a.val => P.C)
        (fun P => P.ribbon) (fun P => (P.rank.trans a.property).le)
    rw [Prod.snd_sum]
    exact (Nat.card_congr (primeRibbonClasses lo hi)).trans Nat.card_sigma

theorem primeRankCounts_four : primeRankCounts 4 = (12,19) := by
  rw [primeRankCounts_eq_sum (by decide) (by decide)]
  simp_rw [primeCounts_eq]
  decide +kernel

/-- In prime rank the two quotient problems already coincide. -/
theorem primeRankCounts_of_prime (p : Nat.Prime n) : primeRankCounts n = counts n := by
  let e : PrimeModel n ≃ ModularRankModel.{1} n :=
    Equiv.subtypeUnivEquiv (fun P =>
      RibbonStructure.isPrimeModular_of_prime_rank P.modular.modular
        (by rw [Nat.card_congr P.numbering.symm,Nat.card_fin]; exact p))
  unfold counts primeRankCounts
  exact Prod.ext (Nat.card_congr (Quotient.congr e (fun _ _ => Iff.rfl)))
    (Nat.card_congr (Quotient.congr e (fun _ _ => Iff.rfl)))

theorem exact_prime_counts :
    primeRankCounts 2 = (6,8) ∧ primeRankCounts 3 = (16,24) ∧
    primeRankCounts 4 = (12,19) ∧ primeRankCounts 5 = (22,26) :=
  ⟨(primeRankCounts_of_prime (by decide)).trans counts_two,
   (primeRankCounts_of_prime (by decide)).trans counts_three, primeRankCounts_four,
   (primeRankCounts_of_prime (by decide)).trans counts_five⟩

end CatLib.LowRankModular
