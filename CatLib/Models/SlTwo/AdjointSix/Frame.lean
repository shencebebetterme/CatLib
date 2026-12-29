/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:22:34 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.FSymbol.Vacuum
public import CatLib.Models.SlTwo.AdjointSix.Unique
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing

/-! # Normalized recoupling bases for an arbitrary categorification

Self-duality comes directly from the catalogue table. Closing a self-pairing
on either non-invertible simple gives the same loop. Its value, shifted by
one, is the square root of two in the normal form.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory MonoidalCategory FSymbol
set_option backward.isDefEq.respectTransparency false

abbrev rule := Model.adjointSU2Level6.table
abbrev laws := Model.adjointSU2Level6.table_laws

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)

theorem selfDual (i : Label) (h : categoryTable ℂ e = rule) :
    e i = fusionDualClass ℂ (e i) := (laws.simple_labels ℂ e h).2 i

/-- Fixed exact pairing on a label, without a choice of pivotal structure. -/
abbrev pairing (h : categoryTable ℂ e = rule) (i : Label) :
    ExactPairing (e i).rep (e i).rep :=
  exactPairingCongrRight (X := (e i).rep)
    (eqToIso (congrArg SimpleClass.rep (selfDual e i h)) ≪≫ fusionDualClassRepIso ℂ (e i))

/-- Intrinsic shifted loop of label two. -/
def parameter (h : categoryTable ℂ e = rule) : ℂ :=
  endScalar ℂ ((pairing e h 2).coevaluation' ≫ (pairing e h 2).evaluation') - 1

/-- All simple objects in normalized trivalent bases. -/
structure Frame where
  R : Realization ℂ C allows
  unit : 𝟙_ C ≅ R.X 0
  unital : R.IsUnital 0 unit
  gen : R.Generates
  labels : R.X = fun i => (e i).rep
  adm : Admissible R.fSymbol
  pivots : Pivots R.fSymbol

include h

private theorem admissible (R : Realization ℂ C allows) {u : 𝟙_ C ≅ R.X 0}
    (hu : R.IsUnital 0 u) (l : R.X = fun i => (e i).rep) : Admissible R.fSymbol := by
  refine ⟨R.fSymbol_supported,R.fSymbol_pentagon,R.fSymbol_normalized hu,
    ⟨_,R.fSymbol_isInverse⟩,?_⟩
  let : ExactPairing (R.X 2) (R.X 2) := by rw [l]; exact pairing e h 2
  have m := R.loop_mul_vacuum hu 2 (by decide) (HasScalarEnd.smul_id (k := ℂ) _).symm
  exact right_ne_zero_of_mul (m.symm ▸ one_ne_zero)

theorem frame : Nonempty (Frame e) := by
  have table (i j k : Label) :
      fusionMultiplicity ℂ (e i).rep (e j).rep (e k).rep = if allows i j k then 1 else 0 := by
    change categoryTable ℂ e i j k = _
    rw [h]
    exact (by decide : ∀ i j k, rule i j k = if allows i j k then 1 else 0) i j k
  obtain ⟨R,u,hu,g,l⟩ := Realization.of_numbering (N := allows) e 0
    (laws.simple_labels ℂ e h).1 unit_left unit_right table
  obtain ⟨b,hb,p⟩ := (admissible e h R hu l).normalize
  exact ⟨R.rescale b,u,hu.rescale R hb,g.rescale b,l,admissible e h _ (hu.rescale R hb) l,
    by rw [R.rescale_fSymbol]; exact p⟩

theorem loop_two [p : ExactPairing (e 2).rep (e 2).rep] :
    η_ (e 2).rep (e 2).rep ≫ ε_ (e 2).rep (e 2).rep =
      (parameter e h + 1) • 𝟙 (𝟙_ C) := by
  rw [parameter,sub_add_cancel]
  exact (SelfPairing.loop_eq (k := ℂ) p (pairing e h 2)
    (fun f => ⟨endScalar ℂ f,(HasScalarEnd.smul_id f).symm⟩)).trans (HasScalarEnd.smul_id _).symm

omit h in
theorem Frame.close {e : Label ≃ SimpleClass C} (P : Frame e) (i : Label)
    [p : ExactPairing (e i).rep (e i).rep] {a : ℂ}
    (l : η_ (e i).rep (e i).rep ≫ ε_ (e i).rep (e i).rep = a • 𝟙 (𝟙_ C)) :
    a * P.R.fSymbol i i i i 0 0 = 1 := by
  obtain ⟨q,m⟩ := SelfPairing.transport (eqToIso (congrFun P.labels i).symm) p
  exact P.R.loop_mul_vacuum P.unital i ((by decide : ∀ j, allows j j 0) i) (m.trans l)

theorem Frame.vacuum (P : Frame e) :
    P.R.fSymbol 2 2 2 2 0 0 = parameter e h - 1 := by
  let := pairing e h 2
  have m := P.close 2 (loop_two e h)
  have a := (P.adm.solution P.pivots).quadratic
  apply mul_right_cancel₀ P.adm.vacuum
  linear_combination a - m

theorem quadratic : (parameter e h)^2 = 2 := by
  obtain ⟨P⟩ := frame e h
  simpa only [Frame.vacuum e h P,sub_add_cancel] using (P.adm.solution P.pivots).quadratic

theorem loop_three [p : ExactPairing (e 3).rep (e 3).rep] :
    η_ (e 3).rep (e 3).rep ≫ ε_ (e 3).rep (e 3).rep =
      (parameter e h + 1) • 𝟙 (𝟙_ C) := by
  obtain ⟨P⟩ := frame e h
  let := pairing e h 2
  have m := P.close 2 (loop_two e h)
  have n := P.close 3 (HasScalarEnd.smul_id (k := ℂ) _).symm
  rw [P.adm.other_vacuum P.pivots] at n
  rw [← mul_right_cancel₀ P.adm.vacuum (n.trans m.symm),HasScalarEnd.smul_id]

end CatLib.RankFour.AdjointSix
