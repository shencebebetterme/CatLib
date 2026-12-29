/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:55:11 +08:00
-/
module

public import CatLib.Classification.Modular.WittVacuum

/-! # Fibers of the map from braided classes to Witt classes

The vacuum has four representatives in ranks two to five and gains one
when rank one is included. Each oriented order-three line has three
representatives, one at rank three and two at rank five. Every other
Witt class in the list has a unique braided representative.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory ModularRankModel LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The fiber consists of actual braided equivalence classes. -/
abbrev WittFiber (l : ℕ) (w : WittGroup ℂ) :=
  {p : Σ n : ℕ, BraidedClasses.{1} n // l ≤ p.1 ∧ p.1 ≤ 5 ∧ p.2.witt = w}

namespace WittFiber
variable {l n : ℕ} {w : WittGroup ℂ}

def entry (a : l ≤ n) (b : n ≤ 5) (q : BraidedClasses.{1} n) (h : q.witt = w) :
    WittFiber l w := ⟨⟨n,q⟩,a,b,h⟩

private theorem inject {x y : BraidedClasses.{1} n}
    (h : (⟨n,x⟩ : Σ j : ℕ, BraidedClasses.{1} j) = ⟨n,y⟩) : x = y :=
  (Sigma.mk.inj h).2.eq

theorem nonempty_iff (lo : l ≤ 2) (pos : 1 ≤ l) :
    Nonempty (WittFiber l w) ↔ ∃ x : WittLabel, x.value = w := by
  constructor
  · rintro ⟨⟨⟨n,q⟩,a,b,e⟩⟩
    change l ≤ n at a
    rw [← e]
    by_cases h : n = 1
    · subst n
      exact ⟨.inl (),(one_witt q).symm⟩
    exact WittLabel.of_class (n := n) (by omega) b q
  · rintro ⟨x,rfl⟩
    obtain ⟨P,e⟩ := WittModels.realize lo x
    exact ⟨entry P.1.property.1 P.1.property.2 (Quotient.mk _ P.2) e⟩

variable (pos : 1 ≤ l) (lo : l ≤ 2)
include pos lo

/-- The rank-one contribution, when included, is disjoint from the
four nonminimal braided classes of rank four. -/
def vacuumEquiv :
    ({_x : BraidedClasses.{1} 1 // l ≤ 1} ⊕ Nonminimal 4) ≃ WittFiber l 0 :=
  Equiv.ofBijective (Sum.elim
    (fun x => entry x.property (by decide) x.val (one_witt x.val))
    (fun y => entry (show l ≤ 4 by omega) (by decide) y.val (Four.witt y))) (by
      constructor
      · rintro (x|x) (y|y) h
        · exact congrArg Sum.inl (Subtype.ext (inject (congrArg Subtype.val h)))
        · exact (show (1:ℕ) ≠ 4 by decide) (congrArg (fun u : WittFiber l 0 => u.val.1) h) |>.elim
        · exact (show (4:ℕ) ≠ 1 by decide) (congrArg (fun u : WittFiber l 0 => u.val.1) h) |>.elim
        exact congrArg Sum.inr (Subtype.ext (inject (congrArg Subtype.val h)))
      · rintro ⟨⟨n,q⟩,a,b,e⟩
        change l ≤ n at a
        by_cases one : n = 1
        · subst n
          exact ⟨.inl ⟨q,a⟩,rfl⟩
        obtain ⟨h,bad⟩ := (witt_zero_iff (by omega : 2 ≤ n) b q).mp e
        subst n
        exact ⟨.inr ⟨q,bad⟩,rfl⟩)

theorem card_vacuum : Nat.card (WittFiber l 0) = 4 + if l = 1 then 1 else 0 := by
  have : Finite (BraidedClasses.{1} 1) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (BraidedClasses.{1} 1) by rw [one_braided_class]; decide)).2
  have : Finite (Nonminimal 4) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Nonminimal 4) by rw [Four.card_nonminimal]; decide)).2
  rw [Nat.card_congr (vacuumEquiv pos lo).symm,Nat.card_sum,Four.card_nonminimal,add_comm]
  by_cases e : l = 1
  · subst l
    simp [one_braided_class]
  have empty : IsEmpty {_x : BraidedClasses.{1} 1 // l ≤ 1} :=
    ⟨fun x => (show ¬ l ≤ 1 by omega) x.property⟩
  rw [Nat.card_of_isEmpty,ite_eq_right e]

omit lo in
private theorem nonminimal_five (q : BraidedClasses.{1} n) (a : l ≤ n) (b : n ≤ 5)
    (z : q.witt ≠ 0) (bad : ¬ q.anisotropic) : n = 5 := by
  have ne : n ≠ 1 := by
    rintro rfl
    exact z (one_witt q)
  have large : ¬ (n = 2 ∨ n = 3) := fun h => (no_proper h).false ⟨q,bad⟩
  have four : n ≠ 4 := fun h => z ((witt_zero_iff (by omega) b q).mpr ⟨h,bad⟩)
  omega

/-- Adjoin the anisotropic line to the fiber in rank five. -/
def threeEquiv (i : Fin 2) :
    (Unit ⊕ {q : Nonminimal 5 // q.val.witt = Three.value i}) ≃ WittFiber l (Three.value i) :=
  Equiv.ofBijective (Sum.elim
    (fun _ => entry (show l ≤ 3 by omega) (by decide) (pointedThree i).val (pointedThree_witt i))
    (fun x => entry (show l ≤ 5 by omega) le_rfl x.val.val x.property)) (by
      constructor
      · rintro (⟨⟩|x) (⟨⟩|y) h
        · rfl
        · exact (show (3:ℕ) ≠ 5 by decide)
            (congrArg (fun u : WittFiber l (Three.value i) => u.val.1) h) |>.elim
        · exact (show (5:ℕ) ≠ 3 by decide)
            (congrArg (fun u : WittFiber l (Three.value i) => u.val.1) h) |>.elim
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext (inject (congrArg Subtype.val h))))
      · rintro ⟨⟨n,q⟩,a,b,e⟩
        by_cases t : q.anisotropic
        · have w : q.witt = (pointedThree i).val.witt := e.trans (pointedThree_witt i).symm
          obtain rfl := BraidedClasses.rank_eq_of_witt t (pointedThree i).property w
          have p : (⟨q,t⟩ : MinimalClass 3) = pointedThree i := BraidedClasses.witt_injective w
          obtain rfl : q = (pointedThree i).val := congrArg Subtype.val p
          exact ⟨.inl (),rfl⟩
        have z : q.witt ≠ 0 := fun h =>
          Three.value_ne_neg i (by rw [← show q.witt = Three.value i from e,h,neg_zero])
        obtain rfl := nonminimal_five pos q a b z t
        exact ⟨.inr ⟨⟨q,t⟩,e⟩,rfl⟩)

theorem card_three (i : Fin 2) : Nat.card (WittFiber l (Three.value i)) = 3 := by
  have : Finite (Nonminimal 5) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Nonminimal 5) by rw [Five.card_nonminimal]; decide)).2
  rw [Nat.card_congr (threeEquiv pos lo i).symm,Nat.card_sum,Five.card_witt_fiber]
  simp

theorem card_other (z : w ≠ 0) (t : ¬ ∃ i, Three.value i = w)
    (mem : ∃ x : WittLabel, x.value = w) : Nat.card (WittFiber l w) = 1 := by
  have anis {k : ℕ} (q : BraidedClasses.{1} k) (a : l ≤ k) (b : k ≤ 5) (e : q.witt = w) :
      q.anisotropic := by
    by_contra bad
    obtain rfl := nonminimal_five pos q a b (e ▸ z) bad
    exact t ⟨_,(Five.witt ⟨q,bad⟩).symm.trans e⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,(nonempty_iff lo pos).mpr mem⟩
  rintro ⟨⟨n,x⟩,a,b,e⟩ ⟨⟨k,y⟩,c,d,f⟩
  have h : x.witt = y.witt := e.trans f.symm
  have p := anis x a b e
  have r := anis y c d f
  obtain rfl := BraidedClasses.rank_eq_of_witt p r h
  have eq : (⟨x,p⟩ : MinimalClass n) = ⟨y,r⟩ := BraidedClasses.witt_injective h
  exact Subtype.ext (congrArg (Sigma.mk n) (congrArg Subtype.val eq))

end WittFiber
end CatLib.LowRankModular
