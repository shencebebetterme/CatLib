/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:41:36 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Action
public import CatLib.FusionCategory.Pointed.Braided.EquivariantRibbon
public import CatLib.Models.RankFour.GroupRepresentations
import CatLib.FusionCategory.SmallGlobal.Dihedral
import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Realizing all three braidings of the order-ten dihedral rule

Induction of a generating degree produces a two-dimensional simple. Thus
each equivariantization is nonpointed of dimension ten. The dihedral
recognition theorem identifies the underlying tensor category, and the
positive twist on each orbit sum distinguishes the three braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory LowRankPointed GeneralizedDihedral
open FusionTable FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

abbrev Model (t : Fin 3) := (action t).Model
abbrev ribbon (t : Fin 3) : RibbonStructure (Model t) := (action t).ribbon

variable (t : Fin 3)

theorem model_dimension : fusionGlobalFPDim (C := Model t) ℂ = 10 := by
  rw [(action t).model_dimension,← Nat.card_eq_fintype_card,card_two,card_five]
  norm_num

/-- A free orbit gives a two-dimensional irreducible object. -/
def doublet (a : Five) : Model t := (action t).induced a

theorem simple_doublet (a : Five) (ha : a ≠ 1) : Simple (doublet t a) :=
  (action t).simple_induced a (fun g => inversion_free g a ha)

theorem doublet_dimension (a : Five) : fusionFPDim ℂ (doublet t a) = 2 := by
  rw [doublet,(action t).induced_dimension,← Nat.card_eq_fintype_card,card_two]
  norm_num

theorem twist_doublet (a : Five) :
    (ribbon t).θ.hom.app (doublet t a) = (root ((table t).q a) : ℂ) • 𝟙 _ :=
  (action t).induced_twist a |>.trans (by rw [diagonal]; rfl)

theorem model_not_pointed : ¬ IsPointedTensorCategory (C := Model t) := by
  intro pt
  let a := Cyclic.gen 5
  let := simple_doublet t a (by decide +kernel)
  have h := fusionFPDim_rep_of_invertible ℂ (SimpleClass.of (doublet t a))
    (pt _ inferInstance)
  rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _),doublet_dimension] at h
  norm_num at h

/-- Forgetting the braiding always gives the ordinary dihedral tensor category. -/
theorem model_tensor : TensorCategory.IsTensorEquivalent ℂ (Model t)
    (FDRep ℂ (DihedralGroup 5)) := by
  let := SimpleClass.fintype ℂ (Model t)
  obtain ⟨E,l,a,⟨m⟩⟩ := SmallGlobal.dihedral (by decide : Nat.Prime 5) (by decide)
    (by norm_num; exact model_dimension t) (model_not_pointed t)
  exact (TensorCategory.isTensorEquivalent_iff ..).mpr ⟨E,m,a,l⟩

local instance : NeZero (Nat.card (DihedralGroup 5) : ℂ) :=
  ⟨by exact_mod_cast Nat.card_pos.ne'⟩

theorem model_table : ∃ e : Fin 4 ≃ SimpleClass (Model t),
    categoryTable ℂ e = RankFour.Model.repD10.table := by
  obtain ⟨E,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ..).mp (model_tensor t).symm
  obtain ⟨e,he⟩ := repD10_table
  exact ⟨_,(categoryTable_of_equivalence (k := ℂ) E e).trans he⟩

/-- An actual ribbon realization of the marked table for each parameter. -/
def realization : RibbonRealization.{1,0} ℂ RankFour.Model.repD10.table_laws :=
  .ofTable ℂ _ _ (model_table t).choose (model_table t).choose_spec (ribbon t)

theorem model_braided_iff (s : Fin 3) :
    Nonempty (LinearBraidedEquivalence ℂ (Model s) (Model t)) ↔ s = t := by
  constructor
  · rintro ⟨E⟩
    exact separated s t ((action s).maps_spin (action t) E)
      ((action t).maps_spin (action s) E.symm)
  · rintro rfl
    exact ⟨.refl⟩

end CatLib.RankFour.RepD10
