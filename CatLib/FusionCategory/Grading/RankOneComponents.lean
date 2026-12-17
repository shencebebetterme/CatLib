/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:14:04 +08:00
-/
module

public import CatLib.FusionCategory.FusionGradings
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Pointed.Classification

/-! # Faithful gradings with total dimension equal to the order of the group

The degree map is surjective by faithfulness. If the grading group has the
order of the global Frobenius–Perron dimension, the rank bound makes the
degree map bijective and every simple object invertible. The degree of a
tensor product singles out its simple representative. These are the
multiplication rules used in the reconstruction of twisted graded spaces.

This is the deduction in EGNO 9.14.5 from the faithful grading of 9.14.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
universe u v
section Pointed
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

theorem bijective_and_pointed {G : Type*} [Group G] [Fintype G]
    (d : FusionGrading k C G) (faithful : Function.Surjective d.degree)
    (dim : fusionGlobalFPDim (C := C) k = (Fintype.card G : ℝ)) :
    Function.Bijective d.degree ∧ IsPointedTensorCategory (C := C) := by
  have lower := Fintype.card_le_of_surjective _ faithful
  have upper := rank_le_globalFPDim (C := C) k
  rw [dim] at upper
  have size : Fintype.card (SimpleClass C) = Fintype.card G :=
    le_antisymm (by exact_mod_cast upper) lower
  exact ⟨faithful.bijective_of_nat_card_le (by simp [Nat.card_eq_fintype_card,size]),
    (pointed_iff_globalFPDim_eq_rank k).mpr (dim.trans (congrArg Nat.cast size.symm))⟩

end Pointed
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type v} [Category.{u} C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

/-- Each homogeneous component has exactly one simple class. The resulting
tensor equivalence sends the homogeneous line of degree g to that class. -/
theorem exists_twistedEquivalence {G : Type u} [Group G] [Fintype G]
    (d : FusionGrading k C G) (faithful : Function.Surjective d.degree)
    (dim : fusionGlobalFPDim (C := C) k = (Fintype.card G : ℝ)) :
    ∃ (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ g : G, d.component k C g (E.functor.obj (GradedVec.line k g)) := by
  obtain ⟨bij, pointed⟩ := bijective_and_pointed k d faithful dim
  let label := (Equiv.ofBijective d.degree bij).symm
  have degree (g : G) : d.degree (label g) = g := label.symm_apply_apply g
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let u := fusionUnitClass (C := C) k
  have du : d.degree u = 1 := d.degree_unit
  have unit : Nonempty ((label 1).rep ≅ 𝟙_ C) := by
    rw [show label 1 = u from bij.1 ((degree 1).trans du.symm)]
    exact ⟨fusionUnitClassRepIso k⟩
  have pair (g h : G) : Nonempty ((label (g*h)).rep ≅ (label g).rep ⊗ (label h).rep) := by
    let X := (label g).rep ⊗ (label h).rep
    let : Simple X := ((pointed _ inferInstance).tensor (pointed _ inferInstance)).simple
    let j := SimpleClass.of X
    let e : j.rep ≅ X := SimpleClass.repOfIso X
    have nz : e.hom ≠ 0 := fun z => id_nonzero j.rep (by simpa [z] using e.hom_inv_id.symm)
    have c := (fusion_coeff_ne_zero_iff k (label g) (label h) j).mpr ⟨e.hom,nz⟩
    have dj := d.mul_degree _ _ _ c
    rw [degree,degree] at dj
    rw [show label (g*h) = j from bij.1 ((degree _).trans dj.symm)]
    exact ⟨e⟩
  obtain ⟨ω,hω,E,lin,mon,lines⟩ := PointedFusionCategory.reconstructWithLabels k
    (split_of_isAlgClosed C k) (IsMultifusionCategory.semisimple (k := k)) label unit pair
  refine ⟨ω,hω,E,lin,mon,fun g i ⟨f,hf⟩ => ?_⟩
  let e := (lines g).some
  have nz : f ≫ e.hom ≠ 0 := fun z => hf ((cancel_mono e.hom).mp (by simpa using z))
  let := isIso_of_hom_simple nz
  have equal : i = label g := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ e.hom)⟩
  exact equal ▸ degree g

end CatLib.FusionGrading

