/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:43:06 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Prime
public import CatLib.Classification.Invariant
import CatLib.Modular.MugerCriterion
import CatLib.TensorCategory.Ribbon.Pullback

/-! # Quotients of pointed modular categories by braided and ribbon equivalence

The unlabelled objects live in the standard universes for complex linear
categories. The category recognition and uniqueness theorems used here allow
arbitrary universes. Both quotients forget the numbering of the simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

open CategoryTheory MonoidalCategory PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Invariance
variable {C : Type*} [Category* C] [PointedFusionCategory ℂ C] [BraidedCategory C]

theorem Label.rank_of_equivalent {a : Label}
    (E : Nonempty (LinearBraidedEquivalence ℂ a.Model C)) :
    a.rank = Nat.card (SimpleClass C) := by
  let := finiteUnits ℂ C
  exact ((a.braided_iff C).mp E).rank.trans (card_units C)

/-- Prime status of any choice of modular ribbon on the given braided category. -/
theorem Label.prime_of_equivalent {a : Label}
    (E : Nonempty (LinearBraidedEquivalence ℂ a.Model C))
    {r : RibbonStructure C} (hm : r.IsModular ℂ) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    a.Prime ↔ r.IsPrimeModular ℂ := by
  let := finiteUnits ℂ C
  let := BraidedFusionCategory.ofExisting ℂ C
  have d := (a.braided_iff C).mp E
  have h := rank_bounds a
  rw [d.rank] at h
  exact d.prime_iff.trans (prime_iff_on_simples (units_groupOfSimples ℂ C)
    (q := (fusionForm ℂ C).q) (self_fusionForm ℂ C) hm h.1 h.2).symm

end Invariance

/-- A pointed modular category of rank between two and five. -/
structure Modular extends PointedBraidedFusion ℂ where
  ribbon : RibbonStructure carrier
  modular : ribbon.IsModular ℂ
  lo : 2 ≤ Nat.card (SimpleClass carrier)
  hi : Nat.card (SimpleClass carrier) ≤ 5

namespace Modular

def rank (P : Modular) : ℕ := Nat.card (SimpleClass P.carrier)

def Prime (P : Modular) : Prop :=
  letI := BraidedFusionCategory.ofExisting ℂ P.carrier
  P.ribbon.IsPrimeModular ℂ

/-- Every nondegenerate braided input admits a modular ribbon, so using
`Modular` and forgetting its twist covers all braided inputs. -/
theorem exists_on (C : PointedBraidedFusion ℂ) (nd : IsMugerNondegenerate C.carrier)
    (lo : 2 ≤ Nat.card (SimpleClass C.carrier)) (hi : Nat.card (SimpleClass C.carrier) ≤ 5) :
    ∃ P : Modular, P.toPointedBraidedFusion = C := by
  obtain ⟨a,⟨E⟩,_⟩ := braided_classification nd lo hi
  let r := a.positive.ribbon.pullback E.symm.equiv.functor
  let := BraidedFusionCategory.ofExisting ℂ C.carrier
  exact ⟨⟨C,r,r.isModular_iff_isMugerNondegenerate.mpr nd,lo,hi⟩,rfl⟩

/-- The category presented by a signed row. -/
def model (a : RibbonLabel) : Modular where
  carrier := a.label.Model
  ribbon := a.ribbon
  modular := a.modular
  lo := by rw [a.label.rank_model]; exact (rank_bounds _).1
  hi := by rw [a.label.rank_model]; exact (rank_bounds _).2

/-- The unique signed row of an abstract pointed modular category. -/
def row (P : Modular) : RibbonLabel :=
  (ribbon_classification P.ribbon P.modular P.lo P.hi).choose

theorem realizes (P : Modular) : RibbonStructure.EquivalentOver ℂ P.row.ribbon P.ribbon :=
  (ribbon_classification P.ribbon P.modular P.lo P.hi).choose_spec.1

theorem realizes_braided (P : Modular) :
    Nonempty (LinearBraidedEquivalence ℂ P.row.label.Model P.carrier) := P.realizes.nonempty

@[simp] theorem row_model (a : RibbonLabel) : (model a).row = a :=
  RibbonLabel.unique _ (model a).realizes (RibbonStructure.EquivalentOver.refl ℂ a.ribbon)

@[simp] theorem rank_row (P : Modular) : P.row.label.rank = P.rank :=
  Label.rank_of_equivalent P.realizes_braided

@[simp] theorem prime_row (P : Modular) : P.row.label.Prime ↔ P.Prime :=
  Label.prime_of_equivalent P.realizes_braided P.modular

theorem ribbon_iff (P Q : Modular) :
    RibbonStructure.EquivalentOver ℂ P.ribbon Q.ribbon ↔ P.row = Q.row := by
  refine ⟨fun h => RibbonLabel.unique Q.ribbon (P.realizes.trans h) Q.realizes, fun h => ?_⟩
  have e := P.realizes
  rw [h] at e
  exact e.symm.trans Q.realizes

theorem braided_iff (P Q : Modular) :
    Nonempty (LinearBraidedEquivalence ℂ P.carrier Q.carrier) ↔ P.row.label = Q.row.label := by
  obtain ⟨A⟩ := P.realizes_braided
  obtain ⟨B⟩ := Q.realizes_braided
  constructor
  · rintro ⟨E⟩
    exact Label.unique ⟨A.trans E⟩ ⟨B⟩
  · intro h
    obtain ⟨E⟩ := (Label.braided_iff_eq _ _).mpr h
    exact ⟨(A.symm.trans E).trans B⟩

end Modular

/-- A restriction on rank and primality, applied to the categories themselves. -/
abbrev Family (R : ℕ → Prop → Prop) := {P : Modular // R P.rank P.Prime}

variable (R : ℕ → Prop → Prop)

/-- A quotient relation forgetting the choice of ribbon structure. -/
def braidedSetoid : Setoid (Family R) :=
  LinearBraidedEquivalence.familySetoid ℂ (fun P : Family R => P.val.carrier)

/-- A quotient relation preserving the ribbon structure. -/
def ribbonSetoid : Setoid (Family R) :=
  RibbonStructure.familySetoid ℂ (C := fun P : Family R => P.val.carrier) (fun P => P.val.ribbon)

theorem ribbon_classified : ClassifiedBy (ribbonSetoid R) (fun P => P.val.row)
    (fun a => R a.label.rank a.label.Prime) where
  exists_iff a := by
    constructor
    · intro ha
      have hm : R (Modular.model a).rank (Modular.model a).Prime := by
        rw [← Modular.rank_row, ← Modular.prime_row, Modular.row_model]
        exact ha
      exact ⟨⟨_,hm⟩,Modular.row_model a⟩
    · rintro ⟨P,rfl⟩
      rw [Modular.rank_row, Modular.prime_row]
      exact P.property
  equiv_iff P Q := P.val.ribbon_iff Q.val

theorem braided_classified : ClassifiedBy (braidedSetoid R) (fun P => P.val.row.label)
    (fun a => R a.rank a.Prime) where
  exists_iff a := by
    constructor
    · intro ha
      obtain ⟨P,hP⟩ := ((ribbon_classified R).exists_iff a.positive).mp ha
      exact ⟨P,congrArg RibbonLabel.label hP⟩
    · rintro ⟨P,rfl⟩
      rw [Modular.rank_row, Modular.prime_row]
      exact P.property
  equiv_iff P Q := P.val.braided_iff Q.val

/-- Explicit classification of the quotient by braided equivalence. -/
def braidedClasses : Quotient (braidedSetoid R) ≃ {a : Label // R a.rank a.Prime} :=
  (braided_classified R).classesEquiv

/-- Explicit classification of the quotient by ribbon equivalence. -/
def ribbonClasses : Quotient (ribbonSetoid R) ≃
    {a : RibbonLabel // R a.label.rank a.label.Prime} :=
  (ribbon_classified R).classesEquiv

/-- Counts of actual equivalence classes at a given rank, ordered as braided,
ribbon, prime braided and prime ribbon. -/
def classCounts (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.card (Quotient (braidedSetoid (fun m _ => m = n))),
   Nat.card (Quotient (ribbonSetoid (fun m _ => m = n))),
   Nat.card (Quotient (braidedSetoid (fun m hp => m = n ∧ hp))),
   Nat.card (Quotient (ribbonSetoid (fun m hp => m = n ∧ hp))))

private theorem classCounts_eq (n : ℕ) : classCounts n =
    (Fintype.card {a : Label // a.rank = n},
     Fintype.card {a : RibbonLabel // a.label.rank = n},
     Fintype.card {a : Label // a.rank = n ∧ a.Prime},
     Fintype.card {a : RibbonLabel // a.label.rank = n ∧ a.label.Prime}) := by
  unfold classCounts
  rw [Nat.card_congr (braidedClasses _), Nat.card_congr (ribbonClasses _),
    Nat.card_congr (braidedClasses _), Nat.card_congr (ribbonClasses _)]
  simp only [Nat.card_eq_fintype_card]

/-- Exact counts of equivalence classes of complex pointed modular categories.
In rank four the three semion products account for three braided and ten ribbon
classes outside the prime list. -/
theorem exact_counts :
    classCounts 2 = (2,4,2,4) ∧
    classCounts 3 = (2,2,2,2) ∧
    classCounts 4 = (9,23,6,13) ∧
    classCounts 5 = (2,2,2,2) := by
  obtain ⟨a,b,c,d⟩ := card_labels
  obtain ⟨e,f,g,h⟩ := card_signed_labels
  obtain ⟨i,j,k,l⟩ := card_prime_labels
  obtain ⟨m,n,o,p⟩ := card_prime_signed_labels
  simp only [classCounts_eq, a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p, and_self]

end CatLib.LowRankPointed
