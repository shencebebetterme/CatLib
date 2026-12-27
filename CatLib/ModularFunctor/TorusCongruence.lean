/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TorusBundle/Reduction.lean.
-/
module

public import CatLib.Modular.LinearLift
public import CatLib.Modular.CongruenceDescent

/-! # Congruence-conjugate torus monodromies

The representation-theoretic step in Funar's torus bundle argument works
over every algebraically closed field of characteristic zero. Testing conjugacy at twelve times
the twist level suffices simultaneously for all linear lifts. This computes
the uncorrected trace, before any framing correction for the mapping torus.
-/

public section
open CategoryTheory Matrix
open scoped MatrixGroups Classical

namespace CatLib.CongruenceProjection

/-- A congruence representation takes conjugate reductions to conjugate images. -/
theorem isConj_of_reduction {H : Type*} [Group H] (ρ : SL(2, ℤ) →* H)
    {N : ℕ} [NeZero N] (hker : CongruenceSubgroup.Gamma N ≤ ρ.ker) {A B : SL(2, ℤ)}
    (h : IsConj (reduction N A) (reduction N B)) : IsConj (ρ A) (ρ B) := by
  obtain ⟨f, hf⟩ := exists_congruence_descent ρ hker
  rw [← hf A, ← hf B]
  exact f.map_isConj h

/-- The character of a congruence representation is constant on each conjugacy
class of the reduction, even for matrix coefficients in a commutative ring. -/
theorem trace_eq_of_isConj_reduction {ι k : Type*} [Fintype ι] [DecidableEq ι] [CommRing k]
    (ρ : SL(2, ℤ) →* GL ι k) {N : ℕ} [NeZero N] (hker : CongruenceSubgroup.Gamma N ≤ ρ.ker)
    {A B : SL(2, ℤ)} (h : IsConj (reduction N A) (reduction N B)) :
    (ρ A).val.trace = (ρ B).val.trace := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_reduction ρ hker h)
  rw [← hg, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]

end CatLib.CongruenceProjection

namespace CatLib.FusionCenter
open CongruenceProjection

/-- Conjugacy modulo a single level controls the torus character for
every lift, with no hyperbolicity assumption on the monodromies. -/
theorem ribbon_linearLift_trace_eq (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular k)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) k)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver k r hm)
    {A B : SL(2, ℤ)}
    (h : IsConj (reduction (12 * ribbonTwistLevelOver k r) A)
      (reduction (12 * ribbonTwistLevelOver k r) B)) :
    (ρ A).val.trace = (ρ B).val.trace := by
  have : NeZero (12 * ribbonTwistLevelOver k r) :=
    ⟨(Nat.mul_pos (by decide) (ribbonTwistLevelOver_pos k r)).ne'⟩
  exact trace_eq_of_isConj_reduction ρ
    ((ribbon_linearLift_gamma_le_ker_iff k r hm ρ hρ _).mpr
      (ribbon_linearLift_order_dvd k r hm ρ hρ)) h

end CatLib.FusionCenter
