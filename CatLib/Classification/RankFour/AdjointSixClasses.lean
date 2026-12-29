/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:39:55 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Center
public import CatLib.Models.SlTwo.AdjointSix.Choices
public import CatLib.Classification.Invariant
public import CatLib.Classification.ForgetEquivalence
public import CatLib.Classification.Modular.RankClasses

/-! # Equivalence classes of the rank-four level-six even rule

The two square roots of two classify tensor, braided, and ribbon
realizations. On a fixed tensor category the two orientations become
equivalent through the interchange of the non-invertible labels. The
two forgetful maps thus have singleton fibers in every universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v

/-- The shifted loop in the numbered realization. The invariant forgets
the numbering by `parameter_independent`. -/
abbrev value (P : Realization ℂ laws) := parameter P.labels P.table_eq

theorem tensor_classes :
    ClassifiedBy (Realization.tensorSetoid.{1,0,0} ℂ laws) value (fun z => z^2 = 2) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,p⟩ := realized z h
      exact ⟨(model σ).toRealization,p⟩
    · rintro ⟨P,rfl⟩; exact quadratic P.labels P.table_eq
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    (tensor_iff P.labels P.table_eq Q.labels Q.table_eq)

/-- Forgetting the braiding gives a bijection on equivalence classes. -/
def forgetBraidingEquiv :
    Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ laws) ≃
      Quotient (Realization.tensorSetoid.{u,v,0} ℂ laws) :=
  BraidedRealization.forgetEquiv ℂ laws (fun P => exists_braiding P.labels P.table_eq)
    fun P Q t => (braided_iff P.labels P.table_eq Q.labels Q.table_eq).mpr
      ((tensor_iff P.labels P.table_eq Q.labels Q.table_eq).mp t)

/-- Forgetting the twist gives a bijection on equivalence classes. -/
def forgetRibbonEquiv :
    Quotient (RibbonRealization.ribbonSetoid.{u,v,0} ℂ laws) ≃
      Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ laws) :=
  RibbonRealization.forgetEquivOfUniquePivot ℂ laws
    (fun P => exists_ribbon P.labels P.table_eq)
    (fun P => pivot P.labels P.table_eq)

theorem braided_classes :
    ClassifiedBy (BraidedRealization.braidedSetoid.{1,0,0} ℂ laws)
      (fun P => value P.toRealization) (fun z => z^2 = 2) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,p⟩ := realized z h
      exact ⟨(model σ).toBraidedRealization,p⟩
    · rintro ⟨P,rfl⟩; exact tensor_classes.allowed P.toRealization
  equiv_iff P Q := (BraidedRealization.braidedSetoid_iff P Q).trans
    (braided_iff P.labels P.table_eq Q.labels Q.table_eq)

theorem ribbon_classes :
    ClassifiedBy (RibbonRealization.ribbonSetoid.{1,0,0} ℂ laws)
      (fun P => value P.toRealization) (fun z => z^2 = 2) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,p⟩ := realized z h
      exact ⟨model σ,p⟩
    · rintro ⟨P,rfl⟩; exact tensor_classes.allowed P.toRealization
  equiv_iff P Q := (RibbonRealization.ribbonSetoid_iff P Q).trans
    (ribbon_iff P.labels P.table_eq Q.labels Q.table_eq P.ribbon Q.ribbon)

theorem tensor_count :
    Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ laws)) = 2 := by
  rw [Nat.card_congr tensor_classes.classesEquiv]
  let a : ℂ := value standard.toRealization
  have sq : a^2 = 2 := tensor_classes.allowed _
  refine Nat.card_eq_two_iff.mpr
    ⟨⟨a,sq⟩,⟨-a,by rw [neg_sq,sq]⟩,?_,Set.eq_univ_of_forall ?_⟩
  · intro e
    have w : a = -a := congrArg Subtype.val e
    have z : a = 0 := by linear_combination w / 2
    rw [z] at sq; norm_num at sq
  · rintro ⟨z,h⟩
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans sq.symm)).imp Subtype.ext Subtype.ext

theorem braided_count :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ laws)) = 2 :=
  (Nat.card_congr forgetBraidingEquiv).trans tensor_count

theorem ribbon_count :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ laws)) = 2 :=
  (Nat.card_congr forgetRibbonEquiv).trans braided_count

theorem braiding_fiber (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ laws)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ laws x = q} = 1 :=
  forgetBraidingEquiv.bijective.natCard_fiber q

theorem ribbon_fiber (q : Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ laws)) :
    Nat.card {x // RibbonRealization.forgetRibbon ℂ laws x = q} = 1 :=
  forgetRibbonEquiv.bijective.natCard_fiber q

theorem ribbon_tensor_fiber (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ laws)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ laws
      (RibbonRealization.forgetRibbon ℂ laws x) = q} = 1 :=
  (forgetRibbonEquiv.trans forgetBraidingEquiv).bijective.natCard_fiber q

theorem no_nondegenerate : IsEmpty (BraidedRealization.Nondegenerate.{u,v} laws) :=
  ⟨fun P => degenerate P.val.labels P.val.table_eq P.property⟩

theorem no_modular : IsEmpty (RibbonRealization.Modular.{u,v} laws) :=
  ⟨fun P => not_modular P.val.labels P.val.table_eq P.val.ribbon P.property⟩

theorem nondegenerate_count :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{u,v} laws)) = 0 := by
  have := no_nondegenerate.{u,v}
  exact Nat.card_of_isEmpty

theorem modular_count :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{u,v} laws)) = 0 := by
  have := no_modular.{u,v}
  exact Nat.card_of_isEmpty

end CatLib.RankFour.AdjointSix
