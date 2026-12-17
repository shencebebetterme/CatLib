/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:24:35 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Support
public import CatLib.FusionRing.Grading.GradedFPDimension

/-! # Recognizing faithful gradings by dimension

Translation by a simple identifies the dimensions of its component and the
neutral component. The missing components contribute exactly zero.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical

namespace CatLib.FusionGrading

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- The dimension of the neutral fusion subcategory is the degree-`1`
contribution to the global dimension of the based ring. -/
theorem fpDim_neutralClasses :
    γ.neutralClasses.fpDim = (fusionBasedRingData (C := C) k).componentFPDim γ 1 := by
  rw [ClosedSimpleClasses.fpDim_eq_sum, Finset.sum_filter]
  unfold BasedRingData.componentFPDim
  apply Finset.sum_congr rfl
  intro i _
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  rfl

/-- A finite group grading is faithful iff `FPdim(C) = |G| * FPdim(C₁)`. -/
theorem faithful_iff_fpDim [Fintype G] :
    γ.IsFaithful ↔ fusionGlobalFPDim (C := C) k = Fintype.card G * γ.neutralClasses.fpDim := by
  let R := fusionBasedRingData (C := C) k
  let d := R.componentFPDim γ
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  have total : fusionGlobalFPDim (C := C) k = ∑ g : G, d g := by
    rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
    simp only [d, BasedRingData.componentFPDim]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Equiv.refl_apply,
      fusionFPDim_eq_basedRing, fusionObjectClass_rep]
    rfl
  rw [total, fpDim_neutralClasses, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  constructor
  · intro h
    exact Finset.sum_congr rfl fun g _ => R.componentFPDim_eq_neutral γ u h g
  · intro h g
    by_contra miss
    have pos : 0 < d 1 := by
      have le := ClosedSimpleClasses.strictMono_fpDim.monotone γ.neutralClasses.trivial_le
      rw [ClosedSimpleClasses.fpDim_trivial, fpDim_neutralClasses] at le
      exact lt_of_lt_of_le zero_lt_one le
    have zero (t : G) (ht : ¬ ∃ i, γ.degree i = t) : d t = 0 := by
      push Not at ht
      simp [d, BasedRingData.componentFPDim, ht]
    apply ne_of_lt _ h
    apply Finset.sum_lt_sum
    · intro t _
      by_cases ht : ∃ i, γ.degree i = t
      · obtain ⟨i,rfl⟩ := ht
        exact le_of_eq (by simpa [d] using (R.componentFPDim_translate γ u i 1).symm)
      · rw [zero t ht]
        exact pos.le
    · exact ⟨g, Finset.mem_univ _, (zero g miss).trans_lt pos⟩

end CatLib.FusionGrading
