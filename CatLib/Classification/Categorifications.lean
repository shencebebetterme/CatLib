/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:18:34 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationUniverses
public import CatLib.FusionCategory.Finiteness.Realizations
public import CatLib.FusionCategory.Finiteness.PointedRank

/-! # Counting categorifications of a catalog of fusion rules

The family is specified by a predicate on unnumbered fusion categories.
A complete list of pairwise nonisomorphic based rings splits each of the
three quotients. No braiding, ribbon or nondegeneracy is required of a
tensor realization. The braided and ribbon counts include degenerate ones.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
universe u v

namespace FusionModel

/-- Linear tensor equivalence on a specified family over the same field. -/
def tensorRelation {k : Type*} [Field k] (W : FusionModel.{u,v} k → Prop) :
    Setoid (Subtype W) := (tensorSetoid k).comap Subtype.val

variable (W : FusionModel.{u,v,0} ℂ → Prop)

/-- Braiding choices on the given family of tensor categories. -/
abbrev Braidings := Σ P : Subtype W, BraidedCategory P.val.carrier

/-- Compatible pairs of braidings and ribbons on the same family. -/
abbrev Ribbons := Σ P : Subtype W, RibbonChoices P.val.carrier

def braidedRelation : Setoid (Braidings W) :=
  letI : ∀ P : Braidings W, BraidedCategory P.1.val.carrier := fun P => P.2
  LinearBraidedEquivalence.familySetoid ℂ (fun P : Braidings W => P.1.val.carrier)

def ribbonRelation : Setoid (Ribbons W) :=
  letI : ∀ P : Ribbons W, BraidedCategory P.1.val.carrier := fun P => P.2.1
  RibbonStructure.familySetoid ℂ (C := fun P : Ribbons W => P.1.val.carrier) (fun P => P.2.2)

/-- Tensor, braided and ribbon equivalence classes, in that order. -/
def counts : ℕ × ℕ × ℕ :=
  (Nat.card (Quotient (tensorRelation W)), Nat.card (Quotient (braidedRelation W)),
    Nat.card (Quotient (ribbonRelation W)))

end FusionModel

namespace FusionTable.Entry
variable {ι : Type*} (rows : ι → Entry)

/-- The simple objects need not be numbered in advance. -/
def Supported (P : FusionModel.{u,v,0} ℂ) : Prop :=
  ∃ i, Nonempty (Categorification (rows i).laws.basedRingData ℂ P.carrier)

theorem rank_of_supported {n : ℕ} (h : ∀ i, (rows i).rank = n)
    {P : FusionModel ℂ} (p : Supported rows P) : Nat.card (SimpleClass P.carrier) = n := by
  obtain ⟨i,⟨e⟩⟩ := p
  exact (Nat.card_congr e.indices.symm).trans ((Nat.card_fin _).trans (h i))

variable {W : FusionModel.{u,v,0} ℂ → Prop}
    (sep : Separated rows) (cover : ∀ P, W P ↔ Supported rows P)

def forgetNumbering (i : ι) (P : Realization.{u,v,0} ℂ (rows i).laws) : Subtype W :=
  ⟨⟨P.C⟩,(cover _).mpr ⟨i,⟨P.identification⟩⟩⟩

/-- The decomposition identifies actual tensor equivalence classes. -/
def tensorClasses :
    Quotient (FusionModel.tensorRelation W) ≃
      Σ i, Quotient (Realization.tensorSetoid.{u,v,0} ℂ (rows i).laws) := by
  refine quotientEquivSigma _ _ (forgetNumbering rows cover) (fun _ _ _ => Iff.rfl) ?_ ?_
  · intro i j P Q e
    exact sep i j (relabels_of_tensor P Q
      ((tensorFamilySetoid_iff ℂ (fun P : Subtype W => P.val.carrier) _ _).mp e))
  · intro P
    obtain ⟨i,⟨d⟩⟩ := (cover _).mp P.property
    exact ⟨i,⟨P.val.carrier, d⟩,(FusionModel.tensorRelation W).refl P⟩

/-- A braided equivalence may permute all the simple objects. -/
def braidedClasses :
    Quotient (FusionModel.braidedRelation W) ≃
      Σ i, Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ (rows i).laws) := by
  let f (i : ι) (P : BraidedRealization ℂ (rows i).laws) : FusionModel.Braidings W :=
    ⟨forgetNumbering rows cover i P.toRealization, P.braiding⟩
  refine quotientEquivSigma _ _ f (fun _ _ _ => Iff.rfl) ?_ ?_
  · rintro i j P Q ⟨E⟩
    exact sep i j (relabels_of_braided P Q E)
  · rintro ⟨P,b⟩
    obtain ⟨i,⟨d⟩⟩ := (cover _).mp P.property
    exact ⟨i,.mk ⟨P.val.carrier,d⟩ (braiding := b),(FusionModel.braidedRelation W).refl ⟨P,b⟩⟩

/-- The third decomposition retains the twist as well. -/
def ribbonClasses :
    Quotient (FusionModel.ribbonRelation W) ≃
      Σ i, Quotient (RibbonRealization.ribbonSetoid.{u,v,0} ℂ (rows i).laws) := by
  let f (i : ι) (P : RibbonRealization ℂ (rows i).laws) : FusionModel.Ribbons W :=
    ⟨forgetNumbering rows cover i P.toBraidedRealization.toRealization, P.braiding, P.ribbon⟩
  refine quotientEquivSigma _ _ f (fun _ _ _ => Iff.rfl) ?_ ?_
  · rintro i j P Q ⟨E,_⟩
    exact sep i j (relabels_of_braided P.toBraidedRealization Q.toBraidedRealization E)
  · rintro ⟨P,b,r⟩
    obtain ⟨i,⟨d⟩⟩ := (cover _).mp P.property
    exact ⟨i,⟨.mk ⟨P.val.carrier,d⟩ (braiding := b),r⟩,
      (FusionModel.ribbonRelation W).refl ⟨P,b,r⟩⟩

/-- All three quotients for a single based ring. -/
def counts (a : Entry) : ℕ × ℕ × ℕ :=
  (Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ a.laws)),
   Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ a.laws)),
   Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ a.laws)))

/-- The three counts of one rule apply to realizations in any object and morphism universes. -/
theorem counts_eq_card (a : Entry) : a.counts =
    (Nat.card (Quotient (Realization.tensorSetoid.{u,v,0} ℂ a.laws)),
     Nat.card (Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ a.laws)),
     Nat.card (Quotient (RibbonRealization.ribbonSetoid.{u,v,0} ℂ a.laws))) :=
  Prod.ext (Nat.card_congr (Realization.tensorClassesResize.{1,0,u,v} ℂ a.laws))
    (Prod.ext (Nat.card_congr (BraidedRealization.braidedClassesResize.{1,0,u,v} ℂ a.laws))
      (Nat.card_congr (RibbonRealization.ribbonClassesResize.{1,0,u,v} ℂ a.laws)))

theorem finite_tensor (a : Entry) :
    Finite (Quotient (Realization.tensorSetoid.{u,v,0} ℂ a.laws)) :=
  Realization.finite_tensor ℂ a.laws

theorem finite_braided (a : Entry) :
    Finite (Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ a.laws)) :=
  BraidedRealization.finite_braided ℂ a.laws

theorem finite_ribbon (a : Entry) :
    Finite (Quotient (RibbonRealization.ribbonSetoid.{u,v,0} ℂ a.laws)) :=
  RibbonRealization.finite_ribbon ℂ a.laws

theorem counts_eq_sum [Fintype ι] (s : Separated rows) {V : FusionModel.{u,v,0} ℂ → Prop}
    (h : ∀ P, V P ↔ Supported rows P) :
    FusionModel.counts V = ∑ i, (rows i).counts := by
  let : ∀ i, Finite (Quotient (Realization.tensorSetoid.{u,v,0} ℂ (rows i).laws)) :=
    fun i => (rows i).finite_tensor
  let : ∀ i, Finite (Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ (rows i).laws)) :=
    fun i => (rows i).finite_braided
  let : ∀ i, Finite (Quotient (RibbonRealization.ribbonSetoid.{u,v,0} ℂ (rows i).laws)) :=
    fun i => (rows i).finite_ribbon
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun i _ => (counts_eq_card.{u,v} (rows i)).symm))
  unfold FusionModel.counts
  rw [Nat.card_congr (tensorClasses rows s h), Nat.card_congr (braidedClasses rows s h),
    Nat.card_congr (ribbonClasses rows s h), Nat.card_sigma,Nat.card_sigma,Nat.card_sigma]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sum,Prod.snd_sum]

/-- Combine separated catalogues whose rank ranges are disjoint. -/
theorem separated_sum {κ : Type*} (other : κ → Entry)
    (s : Separated rows) (t : Separated other)
    (disjoint : ∀ i j, (rows i).rank ≠ (other j).rank) :
    Separated (Sum.elim rows other) := by
  intro i j h
  have eq := Nat.card_congr h.choose
  rw [Nat.card_fin,Nat.card_fin] at eq
  cases i <;> cases j
  · exact congrArg Sum.inl (s _ _ h)
  · exact (disjoint _ _ eq).elim
  · exact (disjoint _ _ eq.symm).elim
  · exact congrArg Sum.inr (t _ _ h)

theorem supported_sum {κ : Type*} (other : κ → Entry) (P : FusionModel ℂ) :
    Supported (Sum.elim rows other) P ↔ Supported rows P ∨ Supported other P := by
  simp [Supported]

end FusionTable.Entry
end CatLib
