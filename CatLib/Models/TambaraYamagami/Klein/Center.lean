/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:12:29 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Centralizer
public import CatLib.Models.TambaraYamagami.Klein.Classification
public import CatLib.Classification.Modular.RankClasses

/-! # The symmetric classes of the Klein four-group row

All twenty braidings up to equivalence are degenerate. Four are
symmetric. These occur for the two hyperbolic refinements with the
normalization matching the sign of the Gauss sum, and both roots. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Klein
open CategoryTheory FusionTable CatalogRow
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
local notation "T" => RankFive.table_laws RankFive.Model.tyKlein

theorem degenerate (P : BraidedRealization ℂ T) : ¬ IsMugerNondegenerate P.C :=
  (kleinFourRow.basis P.toRealization).degenerate (by decide)

theorem not_modular (P : RibbonRealization ℂ T) : ¬ P.ribbon.IsModular ℂ :=
  (kleinFourRow.basis P.toRealization).not_modular (by decide) P.ribbon

theorem no_nondegenerate : IsEmpty (BraidedRealization.Nondegenerate T) :=
  ⟨fun P => degenerate P.val P.property⟩

theorem no_modular : IsEmpty (RibbonRealization.Modular T) :=
  ⟨fun P => not_modular P.val P.property⟩

theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} T)) = 0 := by
  let : IsEmpty (BraidedRealization.Nondegenerate.{1,0} T) := no_nondegenerate
  simp

theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} T)) = 0 := by
  let : IsEmpty (RibbonRealization.Modular.{1,0} T) := no_modular
  simp

/-- Exactly two shape and sign pairs give a symmetric braiding. -/
def SymmetricPair (p : Shape × ℤˣ) : Prop :=
  p = (.Hplus,1) ∨ p = (.Hminus,-1)

instance (p : Shape × ℤˣ) : Decidable (SymmetricPair p) := by
  unfold SymmetricPair
  infer_instance

theorem symmetricPair_iff (s : Shape) (ε : ℤˣ) :
    SymmetricPair (s,ε) ↔ s.form = .hyperbolic ∧ cyclicTau 4 ε * s.gauss = 1 := by
  have sq : Real.sqrt 4 = 2 := by norm_num
  cases s <;> rcases Int.units_eq_one_or ε with rfl|rfl <;>
    norm_num [SymmetricPair,Shape.form,Shape.gauss,cyclicTau,sq]

/-- The orthogonal type and Gauss root are independent of the chosen
basis. This test applies to all realizations, not only to the models. -/
theorem symmetric_iff_of_label (P : BraidedRealization ℂ T) (p : BraidedLabel)
    (h : kleinFourRow.braidedInvariant P = braidedLabels p) :
    (∀ X Y : P.C, Centralizes X Y) ↔ SymmetricPair p.1 := by
  let Q := kleinFourRow.basis P.toRealization
  obtain ⟨i⟩ := (BraidedData.orbit_eq_iff Q.braidedData (braidedData p)).mp h
  have r : p.2.val = Q.parameter.α := i.map_root
  have a : (∀ x, Q.χ x x = 1) ↔ p.1.1.form = .hyperbolic := by
    rw [← Form.alternating]
    have u (x : K) : p.1.1.form.pairing (i.equiv x) (i.equiv x) = Q.χ x x := i.map_pairing x x
    exact ⟨fun w => i.equiv.surjective.forall.mpr (fun x => (u x).trans (w x)),
      fun w x => (u x).symm.trans (w _)⟩
  rw [Q.symmetric_iff,a,← r,p.2.property,← symmetricPair_iff]

theorem symmetric_iff (p : BraidedLabel) :
    (∀ X Y : (braidedModel p).C, Centralizes X Y) ↔ SymmetricPair p.1 :=
  symmetric_iff_of_label (braidedModel p) p (kleinFourRow.braidedInvariant_model _)

theorem symmetric_iff_classes (P : BraidedRealization.{1,0} ℂ T) :
    (∀ X Y : P.C, Centralizes X Y) ↔ SymmetricPair (braidedClasses (Quotient.mk _ P)).1 :=
  symmetric_iff_of_label P _ (braidedLabels.apply_symm_apply _).symm

/-- The root can be chosen independently for either symmetric pair. -/
def symmetricClasses :
    {x : BraidedClass T // SymmetricPair (braidedClasses x).1} ≃
      Σ q : {p : Shape × ℤˣ // SymmetricPair p}, Root q.val.1 q.val.2 :=
  (braidedClasses.subtypeEquiv (q:=fun p => SymmetricPair p.1) fun _ => Iff.rfl).trans
    ⟨fun x => ⟨⟨x.val.1,x.property⟩,x.val.2⟩,fun y => ⟨⟨y.1.val,y.2⟩,y.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩

theorem card_symmetric :
    Nat.card {x : BraidedClass T // SymmetricPair (braidedClasses x).1} = 4 := by
  rw [Nat.card_congr symmetricClasses,
    card_roots (I:={p : Shape × ℤˣ // SymmetricPair p}) (fun q => q.val.1) (fun q => q.val.2),
    Nat.card_eq_fintype_card]
  decide

end CatLib.TambaraYamagami.Klein
