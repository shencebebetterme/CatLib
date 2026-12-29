/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:28:17 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Tables

/-! # Classification of metric groups of orders two through five

The signed rows remember the ribbon character. Discarding this coordinate
gives a separate list of representatives for ordinary isometry.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

/-- Labels of the metric groups, up to isometry. -/
abbrev Label := Σ s : Shape, Fin s.formCount

/-- Labels of the metric groups with order-two sign character, up to simultaneous isometry. -/
abbrev RibbonLabel := Σ s : Shape, s.Index

variable {H : Type*} [CommGroup H] [Finite H] (Q : PreMetricForm ℂ H)
  (χ : H →* ℂˣ) (hs : ∀ x, χ x ^ 2 = 1)

namespace Label

/-- The metric Klein group on which each nonunit has spin minus one. -/
def threeFermion : Label := ⟨.kleinFour,1⟩

def rank (a : Label) := a.1.rank

/-- The Klein group has exactly two forms without a nondegenerate order-two factor. -/
def Prime (a : Label) : Prop := a.1 ≠ Shape.kleinFour ∨ a.2.val < 2

instance (a : Label) : Decidable a.Prime := by unfold Prime; infer_instance

def form (a : Label) : PreMetricForm ℂ a.1.G :=
  (a.1.representative_valid ⟨a.2,0⟩).form

theorem metric (a : Label) : a.form.IsMetric :=
  (a.1.representative_valid ⟨a.2,0⟩).metric

/-- The row labels a given quadratic form when a group isomorphism identifies the values. -/
def Describes (a : Label) : Prop :=
  ∃ e : a.1.G ≃* H, ∀ x, Q.q (e x) = a.form.q x

variable {Q}

theorem Describes.rank {a : Label} (d : a.Describes Q) : a.rank = Nat.card H := by
  obtain ⟨e,_⟩ := d
  exact a.1.card.symm.trans (Nat.card_congr e.toEquiv)

private theorem prime_table : ∀ a : Label, a.Prime ↔ a.rank = 4 →
    ∀ x : a.1.G, x ^ 2 = 1 → 2 • (a.1.representative ⟨a.2,0⟩).q x = 0 := by
  decide +kernel

/-- Only in rank four can an order-two element generate a proper modular factor. -/
theorem prime_iff (a : Label) : a.Prime ↔ a.rank = 4 →
    ∀ x : a.1.G, x ^ 2 = 1 → a.form.q x ^ 2 = 1 := by
  rw [prime_table]
  refine imp_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
  change _ ↔ root ((a.1.representative ⟨a.2,0⟩).q x) ^ 2 = 1
  rw [← root_nsmul, ← root_zero (n := a.1.modulus), root_injective.eq_iff]

theorem Describes.prime_iff {a : Label} (d : a.Describes Q) : a.Prime ↔ Nat.card H = 4 →
    ∀ x : H, x ^ 2 = 1 → Q.q x ^ 2 = 1 := by
  obtain ⟨e,he⟩ := d
  rw [a.prime_iff, e.surjective.forall, show a.rank = Nat.card H from a.1.card.symm.trans (Nat.card_congr e.toEquiv)]
  simp only [← map_pow, map_eq_one_iff e e.injective, he]

end Label

namespace RibbonLabel

def label (a : RibbonLabel) : Label := ⟨a.1,a.2.1⟩

def sign (a : RibbonLabel) : a.1.G →* ℂˣ := (a.1.representative_valid a.2).character

theorem sign_sq (a : RibbonLabel) (x : a.1.G) : a.sign x ^ 2 = 1 :=
  (a.1.representative_valid a.2).character_sq x

/-- A single group isomorphism must preserve both self-braidings and signs. -/
def Describes (a : RibbonLabel) : Prop :=
  ∃ e : a.1.G ≃* H, (∀ x, Q.q (e x) = a.label.form.q x) ∧ ∀ x, χ (e x) = a.sign x

variable {Q χ}

theorem describes_iff (a : RibbonLabel) : a.Describes Q χ ↔
    ∃ e : a.1.G ≃* H, (a.1.representative a.2).Describes Q χ e := by
  refine exists_congr fun e => and_congr ?_ Iff.rfl
  exact forall_congr' fun x => iff_of_eq
    (congrArg (Q.q (e x) = ·) (congrArg root (a.1.q_independent a.2 x).symm))

theorem Describes.label {a : RibbonLabel} (d : a.Describes Q χ) : a.label.Describes Q := by
  obtain ⟨e,h,_⟩ := d
  exact ⟨e,h⟩

theorem Describes.unique {a b : RibbonLabel} (d : a.Describes Q χ) (d' : b.Describes Q χ) :
    a = b := by
  obtain ⟨s,a⟩ := a
  obtain ⟨t,b⟩ := b
  obtain ⟨e,he⟩ := (describes_iff _).mp d
  obtain ⟨f,hf⟩ := (describes_iff _).mp d'
  have heq : s = t := Shape.eq_of_equiv (e.trans f.symm)
  subst t
  have h := he.agrees hf
  obtain ⟨i,hi⟩ := Shape.aut_complete (s := s) (e.trans f.symm)
  rw [hi] at h
  exact congrArg (Sigma.mk s) (s.representative_unique a b i h)

variable (Q χ)

include hs in
/-- Every signed metric group in the indicated range admits one and only one row. -/
theorem existsUnique (hm : Q.IsMetric) (lo : 2 ≤ Nat.card H) (hi : Nat.card H ≤ 5) :
    ∃! a : RibbonLabel, a.Describes Q χ := by
  obtain ⟨s,⟨e⟩⟩ := Shape.exists_equiv H lo hi
  obtain ⟨c,hc⟩ := Shape.coordinates Q χ hs (s := s) e
  obtain ⟨a,i,h⟩ := s.representative_complete c (hc.valid hm)
  have d : Describes Q χ ⟨s,a⟩ := (describes_iff _).mpr
    ⟨_, hc.change (s.aut i) h⟩
  exact ⟨_,d,fun _ d' => d'.unique d⟩

end RibbonLabel

namespace Label

/-- Give a braided label the ribbon structure of positive dimensions. -/
def positive (a : Label) : RibbonLabel := ⟨a.1,a.2,0⟩

@[simp] theorem label_positive (a : Label) : a.positive.label = a := rfl

@[simp] theorem positive_sign (a : Label) (x : a.1.G) : a.positive.sign x = 1 := by
  change root ((a.1.representative ⟨a.2,0⟩).sign x) = 1
  rw [a.1.sign_zero, root_zero]

variable {Q}

theorem Describes.positive {a : Label} (d : a.Describes Q) : a.positive.Describes Q 1 := by
  obtain ⟨e,h⟩ := d
  exact ⟨e,h,fun x => (a.positive_sign x).symm⟩

theorem Describes.unique {a b : Label} (d : a.Describes Q) (d' : b.Describes Q) : a = b :=
  congrArg RibbonLabel.label (d.positive.unique d'.positive)

variable (Q)

/-- Ordinary metric groups are classified by the form rows alone. -/
theorem existsUnique (hm : Q.IsMetric) (lo : 2 ≤ Nat.card H) (hi : Nat.card H ≤ 5) :
    ∃! a : Label, a.Describes Q := by
  obtain ⟨a,ha,_⟩ := RibbonLabel.existsUnique Q 1 (by simp) hm lo hi
  exact ⟨_,ha.label, fun _ d => d.unique ha.label⟩

end Label

/-- Number of isometry classes, separately for each order. -/
theorem card_labels :
    Fintype.card {a : Label // a.rank = 2} = 2 ∧
    Fintype.card {a : Label // a.rank = 3} = 2 ∧
    Fintype.card {a : Label // a.rank = 4} = 9 ∧
    Fintype.card {a : Label // a.rank = 5} = 2 := by decide +kernel

theorem card_signed_labels :
    Fintype.card {a : RibbonLabel // a.label.rank = 2} = 4 ∧
    Fintype.card {a : RibbonLabel // a.label.rank = 3} = 2 ∧
    Fintype.card {a : RibbonLabel // a.label.rank = 4} = 23 ∧
    Fintype.card {a : RibbonLabel // a.label.rank = 5} = 2 := by decide +kernel

theorem card_prime_labels :
    Fintype.card {a : Label // a.rank = 2 ∧ a.Prime} = 2 ∧
    Fintype.card {a : Label // a.rank = 3 ∧ a.Prime} = 2 ∧
    Fintype.card {a : Label // a.rank = 4 ∧ a.Prime} = 6 ∧
    Fintype.card {a : Label // a.rank = 5 ∧ a.Prime} = 2 := by decide +kernel

theorem card_prime_signed_labels :
    Fintype.card {a : RibbonLabel // a.label.rank = 2 ∧ a.label.Prime} = 4 ∧
    Fintype.card {a : RibbonLabel // a.label.rank = 3 ∧ a.label.Prime} = 2 ∧
    Fintype.card {a : RibbonLabel // a.label.rank = 4 ∧ a.label.Prime} = 13 ∧
    Fintype.card {a : RibbonLabel // a.label.rank = 5 ∧ a.label.Prime} = 2 := by decide +kernel

end CatLib.LowRankPointed
