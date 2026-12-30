/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:12:10 +08:00
-/
module

public import CatLib.FusionCategory.IsotypicBasis

/-! # Quadratic relations detected on simple summands

The scalar computations in Ce Shen's cubic and odd orthogonal skein
arguments apply to arbitrary endomorphisms. A different constant
term on a selected family of simples contributes exactly the
corresponding support projector. For a simple of multiplicity one,
any splitting gives this projector.
-/

@[expose] public section
namespace CatLib.Semisimple
open CategoryTheory Category Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- An endomorphism acts by a prescribed scalar on a split summand
exactly when it acts by this scalar on the corresponding projector.
The normalization scalar need not be invertible. -/
theorem retract_eigen_iff {k : Type*} [Semiring k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {S W : C} (p : Retract S W) (u : W ⟶ W) (a b : k) :
    a • ((p.r ≫ p.i) ≫ u) = b • (p.r ≫ p.i) ↔ p.i ≫ (a • u) = b • p.i := by
  constructor
  · intro h
    simpa only [Linear.comp_smul,assoc,p.retract_assoc] using p.i ≫= h
  · intro h
    simpa only [Linear.comp_smul,assoc] using p.r ≫= h

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    {W : C}

/-- A quadratic equation on the eigenvalues of each simple summand
gives the same equation on the endomorphism, with a projector term
on the selected support. No multiplicity bound is needed. -/
theorem quadratic_of_simple_spectrum (u : W ⟶ W) (P : SimpleClass C → Prop)
    (a b c : k) {q : k} (nz : q ≠ 0)
    (spectrum : ∀ j : SimpleClass C, 0 < Module.finrank k (j.rep ⟶ W) →
      ∃ v : k, (∀ f : j.rep ⟶ W, f ≫ (q • u) = (q * v) • f) ∧
        v ^ 2 = a + b * v + (if P j then c else 0)) :
    let E : W ⟶ W := (simpleSupportProjector k P).app W
    u ≫ u = a • 𝟙 W + b • u + c • E := by
  dsimp only
  apply FusionCenter.hom_ext_from_simple k
  intro j f
  by_cases n : f = 0
  · rw [n,zero_comp,zero_comp]
  obtain ⟨v,l,hv⟩ := spectrum j (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,n⟩)
  have ev : f ≫ u = v • f := by
    have h := l f
    rw [Linear.comp_smul,mul_smul] at h
    exact smul_right_injective _ nz h
  rw [Preadditive.comp_add,Preadditive.comp_add,Linear.comp_smul,comp_id,
    Linear.comp_smul,Linear.comp_smul,comp_simpleSupportProjector,← assoc,ev,
    Linear.smul_comp,ev,smul_smul,smul_smul,← pow_two,hv,add_smul,add_smul]
  split <;> simp

/-- A correction on a multiplicity-one channel can be written with
any chosen retract, even if other channels have higher multiplicity. -/
theorem quadratic_of_retract_spectrum {i : SimpleClass C} (p : Retract i.rep W)
    (m : Module.finrank k (i.rep ⟶ W) = 1) {u : W ⟶ W} {b c q : k} (nz : q ≠ 0)
    (spectrum : ∀ j : SimpleClass C, 0 < Module.finrank k (j.rep ⟶ W) →
      ∃ v : k, (∀ f : j.rep ⟶ W, f ≫ (q • u) = (q * v) • f) ∧
        v ^ 2 = 1 + b * v + (if j = i then c else 0)) :
    u ≫ u = 𝟙 W + b • u + c • (p.r ≫ p.i) := by
  rw [isotypicProjector_of_retract k p m,SimpleClass.of_rep]
  simpa only [one_smul] using quadratic_of_simple_spectrum k u (· = i) 1 b c nz spectrum

end CatLib.Semisimple
