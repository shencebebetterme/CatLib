/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:48:29 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Dimension
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization

/-! # Intrinsic Tambara–Yamagami rules from a table marking

Only the fusion multiplicities enter. Neither a trivalent basis nor
a scalar normalization nor a chosen monoidal model is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (e : Label A ≃ SimpleClass C)
    (m : ∀ i j l, fusionMultiplicity k (e i).rep (e j).rep (e l).rep = fusion i j l)
include m

theorem fpDim_of_labels (a : Label A) : fusionFPDim k (e a).rep = dimension A a := by
  let f := (Fintype.equivFin (Label A)).symm
  obtain ⟨i,rfl⟩ := f.surjective a
  have t : categoryTable k (f.trans e) = table f := funext fun i =>
    funext fun j => funext fun l => m _ _ _
  exact (categoryTable_fpDim k (f.trans e) i).symm.trans (by rw [t,fpDim_eq])

theorem group_invertible (x : A) : IsTensorInvertible (e (.grp x)).rep :=
  tensorInvertible_of_fusionFPDim_sq k _ (by rw [fpDim_of_labels k e m,dimension_grp,one_pow])

theorem duality_not_invertible (ne : 1 < Fintype.card A) :
    ¬ IsTensorInvertible (e .duality).rep := by
  intro inv
  have q := congrArg (· ^ 2) (fusionFPDim_rep_of_invertible k _ inv)
  rw [fpDim_of_labels k e m,dimension_duality,Real.sq_sqrt (Nat.cast_nonneg _),one_pow] at q
  exact ne.ne' (by exact_mod_cast q)

theorem noninvertible_label {X : C} [Simple X] (h : ¬ IsTensorInvertible X) :
    Nonempty (X ≅ (e .duality).rep) := by
  obtain ⟨a,t⟩ := e.surjective (SimpleClass.of X)
  let q := SimpleClass.repOfIso X
  let i : X ≅ (e a).rep := q.symm ≪≫ eqToIso (congrArg SimpleClass.rep t.symm)
  cases a with
  | grp x => exact (h ((group_invertible k e m x).of_iso i.symm)).elim
  | duality => exact ⟨i⟩

theorem pointed_of_no_duality (B : C) (z : ∀ f : (e .duality).rep ⟶ B, f = 0) :
    pointedSubcategory B := by
  let := SimpleClass.fintype k C
  rw [← ClosedSimpleClasses.invertibles_property k C]
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  rintro ⟨f,hf⟩
  cases a with
  | grp x => exact group_invertible k e m x
  | duality => exact (hf (z f)).elim

theorem rules_of_labels (ne : 1 < Fintype.card A) : HasTambaraYamagamiRules C := by
  have prod : pointedSubcategory ((e .duality).rep ⊗ (e .duality).rep) := by
    apply pointed_of_no_duality k e m
    intro f
    by_contra hf
    have nz : 0 < fusionMultiplicity k (e .duality).rep (e .duality).rep (e .duality).rep :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hf⟩
    rw [m,fusion_duality_duality_duality] at nz
    exact lt_irrefl 0 nz
  refine ⟨⟨fun p => duality_not_invertible k e m ne (p _ inferInstance),?_⟩,?_⟩
  · intro X Y sx sy hx hy
    obtain ⟨a⟩ := noninvertible_label k e m hx
    obtain ⟨b⟩ := noninvertible_label k e m hy
    exact (tensorSerreClosure_isTensor IsTensorInvertible).of_iso (a ⊗ᵢ b).symm prod
  · intro X Y sx sy hx hy
    obtain ⟨a⟩ := noninvertible_label k e m hx
    obtain ⟨b⟩ := noninvertible_label k e m hy
    exact ⟨a ≪≫ b.symm⟩

end CatLib.TambaraYamagami
