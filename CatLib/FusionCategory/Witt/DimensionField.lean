/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:31:36 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CondensationField
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.Galois

/-! # Witt subgroups defined by dimension fields

Gannon and Schopieray, arXiv:1912.12260, Lemmas 3.6–3.7 and
Proposition 3.8. The field of the completely anisotropic representative
is the intersection of the dimension fields of all representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory IntermediateField
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Model k}

/-- The global dimension field of a concrete representative. -/
def Model.fpField (X : Model k) : IntermediateField ℚ ℂ :=
  ℚ⟮(fusionGlobalFPDim (C := X.C) k : ℂ)⟯

/-- The field Φ of a Witt class. -/
def dimensionField (x : WittGroup k) : IntermediateField ℚ ℂ :=
  ⨅ (X : Model k) (_ : classOf X = x), X.fpField

theorem dimensionField_le {x : WittGroup k} (e : classOf X = x) :
    dimensionField x ≤ X.fpField :=
  iInf_le_of_le X (iInf_le_of_le e le_rfl)

theorem Step.fpField_le (s : Step X Y) : Y.fpField ≤ X.fpField := by
  cases s with
  | condense A h _ =>
    exact adjoin_simple_le_iff.mpr (LocalModules.globalFPDim_mem_globalFPField k A h)

theorem Reduces.fpField_le (s : Reduces X Y) : Y.fpField ≤ X.fpField := by
  induction s with
  | refl => exact le_rfl
  | tail _ h ih => exact h.fpField_le.trans ih

/-- Lemma 3.6. The intersection is attained by the anisotropic representative. -/
theorem dimensionField_eq (a : IsCompletelyAnisotropic k X.C) :
    dimensionField (classOf X) = X.fpField := by
  refine le_antisymm (dimensionField_le rfl) (le_iInf fun Y => le_iInf fun e => ?_)
  obtain ⟨Z, s, b, f⟩ := exists_anisotropic_reduction Y
  obtain ⟨E⟩ := anisotropic_unique (e.symm.trans f) a b
  have eq : X.fpField = Z.fpField := by
    unfold Model.fpField
    rw [fusionGlobalFPDim_equivalence k E.equiv]
  exact eq.le.trans s.fpField_le

theorem dimensionField_finite (x : WittGroup k) : FiniteDimensional ℚ (dimensionField x) := by
  obtain ⟨X,a,rfl⟩ := exists_anisotropic x
  rw [dimensionField_eq a, Model.fpField]
  apply adjoin.finiteDimensional
  have h : IsIntegral ℤ (fusionGlobalFPDim (C := X.C) k : ℂ) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr (fusionGlobalFPDim_isIntegral k)
  exact h.tower_top

theorem dimensionField_le_iff (x : WittGroup k) (K : IntermediateField ℚ ℂ) :
    dimensionField x ≤ K ↔
      ∃ X : Model k, classOf X = x ∧ (fusionGlobalFPDim (C := X.C) k : ℂ) ∈ K := by
  constructor
  · intro h
    obtain ⟨X,a,rfl⟩ := exists_anisotropic x
    rw [dimensionField_eq a] at h
    exact ⟨X, rfl, adjoin_simple_le_iff.mp h⟩
  · rintro ⟨X,e,h⟩
    exact (dimensionField_le e).trans (adjoin_simple_le_iff.mpr h)

/-- Proposition 3.8. Classes whose field is contained in K form an additive subgroup. -/
def dimensionSubgroup (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (K : IntermediateField ℚ ℂ) : AddSubgroup (WittGroup k) where
  carrier := {x | dimensionField x ≤ K}
  zero_mem' := by
    apply (dimensionField_le_iff _ K).mpr
    refine ⟨vec k, vec_zero, ?_⟩
    have e := (congrArg (fun d : ℝ => (d : ℂ)) (FiniteVectorSpaces.fusionGlobalFPDim_eq_one k)).trans
      Complex.ofReal_one
    exact e.symm ▸ K.one_mem
  add_mem' := by
    intro x y hx hy
    obtain ⟨X,rfl,hX⟩ := (dimensionField_le_iff x K).mp hx
    obtain ⟨Y,rfl,hY⟩ := (dimensionField_le_iff y K).mp hy
    refine (dimensionField_le_iff _ K).mpr ⟨X.tensor Y, tensor_class X Y, ?_⟩
    rw [← (X.tensorProduct Y).globalFPDim, Complex.ofReal_mul]
    exact K.mul_mem hX hY
  neg_mem' := by
    intro x hx
    obtain ⟨X,rfl,hX⟩ := (dimensionField_le_iff x K).mp hx
    exact (dimensionField_le_iff _ K).mpr ⟨X.reverse, reverse_class X, hX⟩

variable (k) in
theorem dimensionSubgroup_mono : Monotone (dimensionSubgroup k) :=
  fun _ _ h _ hx => le_trans hx h

variable (k) in
theorem rationalSubgroup_le (K : IntermediateField ℚ ℂ) :
    dimensionSubgroup k ⊥ ≤ dimensionSubgroup k K :=
  dimensionSubgroup_mono k bot_le

variable (k) in
theorem dimensionSubgroup_inf (K L : IntermediateField ℚ ℂ) :
    dimensionSubgroup k (K ⊓ L) = dimensionSubgroup k K ⊓ dimensionSubgroup k L := by
  ext x
  exact le_inf_iff (a := K) (b := L) (c := dimensionField x)

/-- The scalar-change action on the Witt group preserves membership in W_K. -/
theorem conjugate_mem_dimensionSubgroup (σ : k ≃+* k) {K : IntermediateField ℚ ℂ}
    {x : WittGroup k} (h : x ∈ dimensionSubgroup k K) :
    conjugate σ x ∈ dimensionSubgroup k K := by
  obtain ⟨X,rfl,hX⟩ := (dimensionField_le_iff x K).mp h
  refine (dimensionField_le_iff _ K).mpr ⟨X.conjugate σ, (conjugate_classOf σ X).symm, ?_⟩
  have eq : fusionGlobalFPDim (C := (X.conjugate σ).C) k = fusionGlobalFPDim (C := X.C) k :=
    conjugate_globalFPDim (C := X.C) σ
  rwa [eq]

/-- Changing scalars by σ and then σ⁻¹ restores the original class. -/
theorem conjugate_symm_apply (σ : k ≃+* k) (x : WittGroup k) :
    conjugate σ.symm (conjugate σ x) = x := by
  obtain ⟨X,rfl⟩ := classOf_surjective x
  rw [conjugate_classOf, conjugate_classOf]
  have sm (U V : X.C) (g : U ⟶ V) (a : k) : σ.symm (σ a) • g = a • g := by simp
  apply of_equivalence
  refine { equiv := CategoryTheory.Equivalence.refl
           braided := inferInstanceAs (𝟭 X.C).Braided
           additive := inferInstanceAs (𝟭 X.C).Additive
           linear := ?_ }
  constructor
  intro Y Z f r
  exact sm Y Z f r

theorem conjugate_mem_dimensionSubgroup_iff (σ : k ≃+* k) (K : IntermediateField ℚ ℂ)
    (x : WittGroup k) : conjugate σ x ∈ dimensionSubgroup k K ↔ x ∈ dimensionSubgroup k K :=
  ⟨fun h => conjugate_symm_apply σ x ▸ conjugate_mem_dimensionSubgroup σ.symm h,
    conjugate_mem_dimensionSubgroup σ⟩

theorem dimensionField_conjugate (σ : k ≃+* k) (x : WittGroup k) :
    dimensionField (conjugate σ x) = dimensionField x := by
  apply le_antisymm
  · exact (conjugate_mem_dimensionSubgroup_iff σ (dimensionField x) x).mpr (le_refl (dimensionField x))
  · exact (conjugate_mem_dimensionSubgroup_iff σ (dimensionField (conjugate σ x)) x).mp (le_refl (dimensionField (conjugate σ x)))

end CatLib.Witt
