/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:43:32 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Phases
public import CatLib.FusionCategory.ModularHeight.PowerBound

/-! # The unique invertible and the two twist-one labels at type G₂ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
open ModularHeight

/-- Multiplication by the vector has at least two distinct outputs
on every nonunit label. -/
theorem two_steps : ∀ a : Label, a ≠ empty →
    ∃ b c, b ≠ c ∧ Adj a b ∧ Adj a c := by decide +kernel

theorem invertible_empty (a : Label) (h : IsTensorInvertible (labels a).rep) : a = empty := by
  by_contra ne
  obtain ⟨b,c,d,hb,hc⟩ := two_steps a ne
  let := h.isEquivalence_tensorRight
  let : Simple ((labels vector).rep ⊗ (labels a).rep) :=
    simple_obj (tensorRight (labels a).rep) (labels vector).rep
  have eq (x : Label) (t : Adj a x) : Nonempty ((labels x).rep ≅
      (labels vector).rep ⊗ (labels a).rep) := by
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℂ ((labels x).rep ⟶ (labels vector).rep ⊗ (labels a).rep) by
        rw [vector_fusion,ite_eq_left t]; exact one_pos)
    let := (isIso_iff_nonzero f).mpr hf
    exact ⟨asIso f⟩
  exact d (labels.injective (by
    simpa using SimpleClass.of_eq_iff.mpr ⟨(eq b hb).some ≪≫ (eq c hc).some.symm⟩))

theorem trivial (g : (Skeleton S)ˣ) : g = 1 := by
  obtain ⟨a,e⟩ := labels.surjective (row ℂ g)
  have v := (congrArg (fun i => toSkeleton (SimpleClass.rep i)) e).trans (row_degree g)
  have i := (isTensorInvertible_iff_isUnit _).mpr (v.symm ▸ g.isUnit :
    IsUnit (toSkeleton (labels a).rep))
  rw [invertible_empty a i,labels_empty] at v
  exact Units.ext (v.symm.trans (toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso ℂ⟩))

def multiplicity (A : S) (i : Label) : ℕ := Module.finrank ℂ ((labels i).rep ⟶ A)

variable {A : S} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
include h

theorem sum_multiplicity {D : Type} [AddCommMonoid D] (f : Label → D) (hf : ∀ i, multiplicity A i = 0 → f i = 0) :
    ∑ i : Label, f i = f empty + f extra := by
  rw [← Finset.sum_subset (Finset.subset_univ {empty,extra}) (by
    intro i _ hi
    apply hf
    by_contra ne
    have t := twistScalar_eq_one_of_occurs ℂ R A (S_positive.twist_eq_id h) (labels i) ne
    have u := (twist_eq_one_iff i).mp (((quantumModel .G₂ 4).twistScalar_eq i).symm.trans t)
    exact hi (by simpa using u))]
  rw [Finset.sum_insert (by decide),Finset.sum_singleton]

theorem dimensions :
    fusionFPDim ℂ A = 1 + multiplicity A extra * dim extra ∧
    Module.finrank ℂ (A ⟶ A) = 1 + multiplicity A extra ^ 2 := by
  let := SimpleClass.fintype ℂ S
  have one : multiplicity A empty = 1 := by
    rw [multiplicity,labels_empty]
    exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl A)).finrank_eq.trans h.2
  constructor
  · rw [fusionFPDim_sum_simples,← Equiv.sum_comp labels]
    change ∑ i, (multiplicity A i : ℝ) * dim i = _
    rw [sum_multiplicity h _ (by intro i hi; simp [hi]),one,dim_empty]
    simp
  · rw [← sum_multiplicity_sq,← Equiv.sum_comp labels]
    change ∑ i, multiplicity A i ^ 2 = _
    rw [sum_multiplicity h _ (by intro i hi; simp [hi]),one,one_pow]

end CatLib.WZW.ExceptionalFour
