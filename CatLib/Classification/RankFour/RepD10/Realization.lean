/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:54:34 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Classes

/-! # Realization of all five doublet eigenvalues

Relabelling the two doublets realizes the inverse eigenvalue without
changing the category. This accounts for the five allowed labelled
values and the three unlabelled equivalence classes. The value one
corresponds to the usual symmetry and trivial twist on representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory FusionCenter TensorCategory LowRankPointed
open FusionTable FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

theorem exists_phase_iff (z : ℂ) : (∃ t, HasPhase t z) ↔ z ^ 5 = 1 := by
  constructor
  · rintro ⟨t,h⟩
    exact h.fifth
  · intro h
    let u := Units.mk0 z (by intro e; rw [e] at h; norm_num at h)
    have hu : u ^ 5 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h)
    obtain ⟨a,ha⟩ := exists_root (n := 10) u (by rw [show 10 = 5 * 2 by decide,pow_mul,hu,one_pow])
    have a5 : 5 • a = 0 := root_injective (by rw [root_nsmul,ha,hu,root_zero])
    have enum : ∀ x : ZMod 10, 5 • x = 0 → ∃ i, x = (table i).q (Cyclic.gen 5) ∨
        x = (table i).q (Cyclic.gen 5 ^ 2) := by decide +kernel
    obtain ⟨t,ht⟩ := enum a a5
    refine ⟨t,?_⟩
    rcases ht with rfl|rfl
    · exact .inl (congrArg Units.val ha.symm)
    · exact .inr ((congrArg Units.val ha.symm).trans (phase_inverse t))

/-- The transposition of the two doublets acts on the numbered table. -/
theorem swap_doublets {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repD10.table) :
    categoryTable ℂ ((Equiv.swap 2 3).trans e) = RankFour.Model.repD10.table := by
  funext i j k
  let p : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  change categoryTable ℂ e (p i) (p j) (p k) = _
  rw [h]
  revert i j k
  decide +kernel

private theorem relabel_phase (P : RibbonRealization.{1,0} ℂ laws) (z : ℂ)
    (w : HasPhase (parameter P.table_eq) z) :
    ∃ Q : RibbonRealization.{1,0} ℂ laws, twistScalar ℂ Q.ribbon (Q.labels 2) = z := by
  rcases (w.eq_iff (has_phase P.table_eq P.ribbon)).mp rfl with u|u
  · exact ⟨P,u.symm⟩
  · let p := Equiv.swap (2 : Fin 4) 3
    let Q := RibbonRealization.ofTable ℂ laws P.C (p.trans P.labels)
      (swap_doublets P.table_eq) P.ribbon
    refine ⟨Q,?_⟩
    change twistScalar ℂ P.ribbon (P.labels (Equiv.swap 2 3 2)) = z
    rw [Equiv.swap_apply_left,twist_inv P.table_eq,u]

/-- Every fifth root occurs as the twist of the doublet in slot two. -/
theorem realizable_iff (z : ℂ) :
    (∃ P : RibbonRealization.{1,0} ℂ laws, twistScalar ℂ P.ribbon (P.labels 2) = z) ↔
      z ^ 5 = 1 := by
  constructor
  · rintro ⟨P,rfl⟩
    exact twist_pow P.table_eq P.ribbon
  · intro h
    obtain ⟨t,w⟩ := (exists_phase_iff z).mpr h
    have tag : parameter (realization t).table_eq = t := parameter_model t
    exact relabel_phase (realization t) z (tag.symm ▸ w)

local instance : NeZero (Nat.card (DihedralGroup 5) : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

abbrev Ordinary := FDRep ℂ (DihedralGroup 5)

theorem ordinary_parameter : ribbonParameter repD10_ribbon = 0 :=
  (symmetric_iff_zero repD10_table.choose_spec).mp (fun _ _ => centralizes_of_symmetric _ _)

section Ordinary
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repD10.table)
include h

theorem ordinary_iff : IsBraidedEquivalent ℂ C Ordinary ↔ ∀ X Y : C, Centralizes X Y := by
  have z : parameter repD10_table.choose_spec = 0 := ordinary_parameter
  rw [braided_iff h repD10_table.choose_spec,z,symmetric_iff_zero h]

theorem ordinary_ribbon_iff (r : RibbonStructure C) :
    IsRibbonEquivalent ℂ r.θ (symmetricRibbon Ordinary).θ ↔ twistScalar ℂ r (e 2) = 1 := by
  let := unique_pivot h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ (symmetricRibbon Ordinary)).trans
    ((ordinary_iff h).trans (symmetric_iff h r))

end Ordinary

theorem model_ordinary_iff (t : Fin 3) :
    IsBraidedEquivalent ℂ (Model t) Ordinary ↔ t = 0 :=
  (ordinary_iff (model_table t).choose_spec).trans (model_symmetric_iff t)

theorem model_ordinary_ribbon :
    IsRibbonEquivalent ℂ (ribbon 0).θ (symmetricRibbon Ordinary).θ := by
  let := unique_pivot (model_table 0).choose_spec
  exact ((ribbon 0).ribbon_iff_braided_of_unique_pivot ℂ _).mpr ((model_ordinary_iff 0).mpr rfl)

end CatLib.RankFour.RepD10
