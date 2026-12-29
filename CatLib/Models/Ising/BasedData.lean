/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:16 +08:00
-/
module

public import CatLib.Models.Ising.RibbonClassification
public import CatLib.Models.Ising.SpinPairing
public import CatLib.Modular.RibbonEquiv

/-! # Ribbon data on any category with the Ising fusion ring

Move from the rank-three table order to the order vacuum, fermion, spin.
The formulas hold in this specified basis on the original category, for
both choices of ribbon. They detect the complete ribbon parameter using
just the spin dimension and spin twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising.Marking
open CategoryTheory FusionCenter RibbonStructure
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

section Tensor
variable {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D] (Q : Marking C)

/-- Labels in the same order as the Ising S-matrix. -/
def labels : Label ≃ SimpleClass C := (Equiv.swap 1 2).trans Q.indices

@[simp] theorem labels_unit : Q.labels 0 = fusionUnitClass ℂ := by
  simpa [labels, show (Equiv.swap 1 2 : Equiv.Perm Label) 0 = 0 by decide] using Q.indices_unit

theorem map_labels (R : Marking D) (E : C ≌ D)
    [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] (i : Label) :
    SimpleClass.mapEquivalence E.functor (Q.labels i) = R.labels i :=
  congrArg (fun f : Fin 3 ≃ SimpleClass D => f (Equiv.swap 1 2 i)) (Q.map_indices R E)

end Tensor

/-- The labelling recovered from a fermionic extension agrees with the
one recovered from the prescribed identification of Grothendieck rings. -/
theorem labels_of_numbering {X : Witt.Model ℂ} {r : RibbonStructure X.C} {θ : ℂ}
    (Q : Marking X.C) (n : ModularHeight.IsingNumbering X r θ) :
    Q.labels = n.e := by
  have u := Q.labels_unit.trans n.unit.symm
  have h : ¬ IsTensorInvertible (n.e 2).rep := by
    intro inv
    have e := n.spin_sq
    rw [fusionFPDim_rep_of_invertible ℂ _ inv] at e
    norm_num at e
  have s : Q.labels 2 = n.e 2 := by
    simpa [labels] using (SimpleClass.eq_of_iso (Q.spin_iso h).some).symm
  ext i
  fin_cases i
  · exact u
  · obtain ⟨j,hj⟩ := n.e.surjective (Q.labels 1)
    fin_cases j
    · exact False.elim ((by decide : (0 : Label) ≠ 1) (Q.labels.injective (u.trans hj)))
    · exact hj.symm
    · exact False.elim ((by decide : (2 : Label) ≠ 1) (Q.labels.injective (s.trans hj)))
  · exact s

variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] (Q : Marking C)

/-- The chosen braided equivalence identifies the specified simple labels. -/
theorem map_numbering (i : Label) :
    SimpleClass.mapEquivalence Q.equivalence.equiv.functor (Q.labels i) =
      Q.charge.numbering.e i := by
  rw [Q.map_labels Q.charge.marking Q.equivalence.equiv,
    Q.charge.marking.labels_of_numbering Q.charge.numbering]

/-- The three twist scalars for either ribbon on any Ising category. -/
theorem ribbons_twist (b : Bool) (i : Label) :
    twistScalar ℂ (Q.ribbons b) (Q.labels i) =
      (spinSign b i : ℂ) * ![1, -1, (Q.charge : ℂ)] i := by
  have h := Q.equivalence.twistScalar_map (r := Q.ribbons b)
    (s := Q.charge.numbering.ribbons b) (Q.map_ribbons b) (Q.labels i)
  rw [Q.map_numbering] at h
  exact h.symm.trans (Q.charge.numbering.ribbons_twist b i)

/-- The unnormalized Hopf-link matrix for either ribbon. -/
theorem ribbons_sMatrix (b : Bool) (i j : Label) :
    (Q.ribbons b).sMatrix ℂ (Q.labels i) (Q.labels j) =
      (spinSign b i : ℂ) * (spinSign b j : ℂ) * S i j := by
  have h := Q.equivalence.sMatrix_map (r := Q.ribbons b)
    (s := Q.charge.numbering.ribbons b) (Q.map_ribbons b) (Q.labels i) (Q.labels j)
  rw [Q.map_numbering, Q.map_numbering] at h
  exact h.symm.trans (Q.charge.numbering.ribbons_sMatrix Q.charge.positive b i j)

/-- The two spin dimensions have opposite signs. -/
theorem ribbons_dimension (b : Bool) (i : Label) :
    ribbonSimpleDimensionOver ℂ (Q.ribbons b) (Q.labels i) =
      (spinSign b i : ℂ) * dimension i := by
  have eq : S 0 i = dimension i := by fin_cases i <;> rfl
  rw [← sMatrix_vacuum_over, ← Q.labels_unit, Q.ribbons_sMatrix, eq,
    show (spinSign b 0 : ℂ) = 1 by simp [spinSign], one_mul]

private theorem spin_sign_injective {u : ℂ} (ne : u ≠ 0) : Function.Injective
    (fun b => (spinSign b 2 : ℂ) * u) := by
  intro a b h
  have e := mul_right_cancel₀ ne h
  cases a <;> cases b <;> first | rfl | norm_num [spinSign] at e

/-- On a fixed braided Ising category, the spin twist determines the
ribbon structure on all objects. -/
theorem twist_spin_injective : Function.Injective
    (fun r : RibbonStructure C => twistScalar ℂ r (Q.labels 2)) := by
  intro r s h
  obtain ⟨b,rfl⟩ := Q.ribbons.surjective r
  obtain ⟨c,rfl⟩ := Q.ribbons.surjective s
  dsimp only at h
  rw [Q.ribbons_twist, Q.ribbons_twist] at h
  exact congrArg Q.ribbons (spin_sign_injective (Q.charge.primitive.ne_zero (by decide)) h)

/-- The two scalar invariants on the spin line alone distinguish all
sixteen linear ribbon classes. -/
theorem ribbon_iff_spin (R : Marking D) (r : RibbonStructure C) (s : RibbonStructure D) :
    EquivalentOver ℂ r s ↔
      ribbonSimpleDimensionOver ℂ r (Q.labels 2) = ribbonSimpleDimensionOver ℂ s (R.labels 2) ∧
      twistScalar ℂ r (Q.labels 2) = twistScalar ℂ s (R.labels 2) := by
  obtain ⟨b,rfl⟩ := Q.ribbons.surjective r
  obtain ⟨c,rfl⟩ := R.ribbons.surjective s
  rw [Q.ribbon_iff_parameter R, ribbonParameter, ribbonParameter, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Prod.mk.injEq, Q.ribbons_dimension, R.ribbons_dimension,
    Q.ribbons_twist, R.ribbons_twist]
  change Q.charge = R.charge ∧ b = c ↔
    _ ∧ (spinSign b 2 : ℂ) * (Q.charge : ℂ) = (spinSign c 2 : ℂ) * (R.charge : ℂ)
  constructor
  · rintro ⟨e,rfl⟩
    rw [e]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,e⟩
    have ne : dimension 2 ≠ 0 := by
      rw [dimension_spin]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
    obtain rfl := spin_sign_injective ne h
    exact ⟨Subtype.ext (mul_left_cancel₀ (spinSign b 2).ne_zero e),rfl⟩

end CatLib.Ising.Marking
