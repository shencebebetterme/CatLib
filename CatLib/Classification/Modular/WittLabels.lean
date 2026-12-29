/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:35:46 +08:00
-/
module

public import CatLib.Classification.Modular.LowRankCounts
public import CatLib.Classification.Modular.WittFour
public import CatLib.Classification.Modular.WittFive

/-! # Minimal Witt representatives in ranks one through five

Count a braided class only when it is anisotropic. A proper condensation
at rank four contributes the vacuum. A proper condensation at rank five
lands among the already counted rank-three classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory MonoidalCategory ModularRankModel LowRankPointed
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev MinimalClass (n : ℕ) := {q : BraidedClasses.{1} n // q.anisotropic}

theorem no_proper {n : ℕ} (h : n = 2 ∨ n = 3) : IsEmpty (Nonminimal n) := by
  constructor
  rintro ⟨q,bad⟩
  revert bad
  refine Quotient.inductionOn q ?_
  intro P bad
  have m : P.twist.IsModular ℂ := P.modular.modular
  exact bad (m.anisotropic_of_rank_two_or_three (by rw [P.rank_eq]; exact h))

/-- The decomposition occurs on actual braided equivalence classes. -/
theorem card_split {n : ℕ} (p : 0 < (counts n).1) :
    Nat.card (MinimalClass n) + Nat.card (Nonminimal n) = (counts n).1 := by
  classical
  have : Finite (BraidedClasses.{1} n) := (Nat.card_pos_iff.mp p).2
  exact Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl
    (BraidedClasses.anisotropic (n := n))))

theorem minimal_counts :
    Nat.card (MinimalClass 2) = 6 ∧ Nat.card (MinimalClass 3) = 16 ∧
    Nat.card (MinimalClass 4) = 29 ∧ Nat.card (MinimalClass 5) = 18 := by
  obtain ⟨two,three,four,five⟩ := exact_counts
  have t := card_split (n := 2) (by rw [two]; decide)
  have u := card_split (n := 3) (by rw [three]; decide)
  have v := card_split (n := 4) (by rw [four]; decide)
  have w := card_split (n := 5) (by rw [five]; decide)
  let := no_proper (n := 2) (.inl rfl)
  let := no_proper (n := 3) (.inr rfl)
  rw [two,show Nat.card (Nonminimal 2) = 0 from Nat.card_of_isEmpty, Nat.add_zero] at t
  rw [three,show Nat.card (Nonminimal 3) = 0 from Nat.card_of_isEmpty, Nat.add_zero] at u
  rw [four,Four.card_nonminimal] at v
  rw [five,Five.card_nonminimal] at w
  exact ⟨t,u,by omega,by omega⟩

theorem minimal_ne_zero {n : ℕ} (lo : 2 ≤ n) (x : MinimalClass n) :
    x.val.witt ≠ 0 := by
  rcases x with ⟨q,a⟩
  revert a
  refine Quotient.inductionOn q ?_
  intro P a z
  have m : P.twist.IsModular ℂ := P.modular.modular
  have one : Nat.card (SimpleClass P.carrier) = 1 :=
    (m.nondegenerateModel.wittClass_eq_zero_iff_rank_one a).mp z
  rw [P.rank_eq] at one
  omega

theorem Four.witt (x : Nonminimal 4) : x.val.witt = 0 := by
  rcases x with ⟨q,bad⟩
  revert bad
  refine Quotient.inductionOn q ?_
  intro P bad
  have m : P.twist.IsModular ℂ := P.modular.modular
  exact (m.wittClass_eq_zero_iff (by rw [P.rank_eq]; decide)).mpr (.inr ⟨P.rank_eq,bad⟩)

/-- Both oriented targets of rank-five condensation already occur in
rank three. -/
def pointedThree (i : Fin 2) : MinimalClass 3 :=
  ⟨braidedClassOf (Three.label i).positive.modular (Three.label i).rank_model,
    (BraidedClasses.anisotropic_braidedClassOf _ _).mpr ((Three.label i).anisotropic Nat.prime_three)⟩

theorem pointedThree_witt (i : Fin 2) : (pointedThree i).val.witt = Three.value i := by
  unfold pointedThree
  rw [BraidedClasses.witt_braidedClassOf]
  exact (Three.label i).positive.modular.nondegenerateModel.wittClass_eq
    (M := (Three.label i).wittModel) LinearBraidedEquivalence.refl

/-- The left summand represents the vacuum. The right summand uses
actual braided classes of completely anisotropic categories. -/
abbrev WittLabel := Unit ⊕ Σ i : Fin 4, MinimalClass (i.val+2)

namespace WittLabel

def value : WittLabel → WittGroup ℂ
  | .inl _ => 0
  | .inr ⟨_,x⟩ => x.val.witt

theorem value_injective : Function.Injective value := by
  rintro (⟨⟩|⟨i,x⟩) (⟨⟩|⟨j,y⟩) e
  · rfl
  · exact (minimal_ne_zero (by omega) y e.symm).elim
  · exact (minimal_ne_zero (by omega) x e).elim
  · have rank := BraidedClasses.rank_eq_of_witt x.property y.property e
    have ij : i = j := Fin.ext (by omega)
    subst j
    exact congrArg (fun z : MinimalClass (i.val+2) => (Sum.inr ⟨i,z⟩ : WittLabel))
      (BraidedClasses.witt_injective e)

theorem card : Nat.card WittLabel = 70 := by
  obtain ⟨a,b,c,d⟩ := minimal_counts
  have fin (i : Fin 4) : Finite (MinimalClass (i.val+2)) := by
    apply (Nat.card_pos_iff.mp ?_).2
    fin_cases i
    · exact a.symm ▸ (by decide : 0 < 6)
    · exact b.symm ▸ (by decide : 0 < 16)
    · exact c.symm ▸ (by decide : 0 < 29)
    · exact d.symm ▸ (by decide : 0 < 18)
  rw [WittLabel,Nat.card_sum,Nat.card_sigma]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.zero_add,
    Fin.sum_univ_zero, Nat.add_zero]
  change Nat.card Unit + (Nat.card (MinimalClass 2) + (Nat.card (MinimalClass 3) +
    (Nat.card (MinimalClass 4) + Nat.card (MinimalClass 5)))) = 70
  rw [a,b,c,d,Nat.card_eq_fintype_card]
  decide

theorem of_class {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) (x : BraidedClasses.{1} n) :
    ∃ i, value i = x.witt := by
  by_cases a : x.anisotropic
  · have e : ∃ i : Fin 4, i.val+2 = n := ⟨⟨n-2,by omega⟩,by simp;omega⟩
    obtain ⟨i,rfl⟩ := e
    exact ⟨.inr ⟨i,x,a⟩,rfl⟩
  · let y : Nonminimal n := ⟨x,a⟩
    interval_cases n
    · exact ((no_proper (n := 2) (.inl rfl)).false y).elim
    · exact ((no_proper (n := 3) (.inr rfl)).false y).elim
    · exact ⟨.inl (),(Four.witt y).symm⟩
    · let i := (Five.nonminimalClasses y).1
      exact ⟨.inr ⟨1,pointedThree i⟩,(pointedThree_witt i).trans (Five.witt y).symm⟩

end WittLabel
end CatLib.LowRankModular
