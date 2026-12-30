/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:42:51 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorParts
public import CatLib.FusionCategory.Grading.PulledComponents
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! # Degrees occurring in a graded object

Taking the set of degrees sends a biproduct to a union and a tensor
product to the ordered product of sets. These identities hold for
arbitrary groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical Pointwise ZeroObject
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

/-- The degrees of the simple constituents of an individual object. -/
def objectDegrees (X : C) : Set G :=
  γ.degree '' {i | ∃ f : i.rep ⟶ X, f ≠ 0}

theorem objectDegrees_subset_support (X : C) :
    γ.objectDegrees X ⊆ γ.support :=
  fun _ ⟨i,_,hi⟩ => (γ.mem_support_iff _).mpr ⟨i,hi⟩

theorem objectDegrees_finite (X : C) : (γ.objectDegrees X).Finite :=
  (Set.toFinite _).image _

theorem objectDegrees_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    γ.objectDegrees X ⊆ γ.objectDegrees Y := by
  rintro _ ⟨i,⟨e,ne⟩,rfl⟩
  exact ⟨i,⟨e ≫ f,fun z => ne ((cancel_mono f).mp (z.trans zero_comp.symm))⟩,rfl⟩

theorem objectDegrees_iso {X Y : C} (e : X ≅ Y) :
    γ.objectDegrees X = γ.objectDegrees Y :=
  Set.Subset.antisymm (γ.objectDegrees_mono e.hom) (γ.objectDegrees_mono e.inv)

theorem mem_objectDegrees_iff (g : G) (X : C) :
    g ∈ γ.objectDegrees X ↔ 0 < fusionFPDim k (γ.homogeneousPart g X).obj :=
  (γ.homogeneousPart_fpDim_pos_iff g X).symm

theorem component_iff_objectDegrees (g : G) (X : C) :
    γ.component k C g X ↔ γ.objectDegrees X ⊆ {g} := by
  rw [component_iff_homogeneousPart_fpDim,Set.subset_def]
  simp only [γ.mem_objectDegrees_iff,Set.mem_singleton_iff]

@[simp] theorem objectDegrees_rep (i : SimpleClass C) :
    γ.objectDegrees i.rep = {γ.degree i} := by
  ext g
  rw [γ.mem_objectDegrees_iff,γ.homogeneousPart_rep_pos_iff,Set.mem_singleton_iff,eq_comm]

@[simp] theorem objectDegrees_unit : γ.objectDegrees (𝟙_ C) = {1} := by
  rw [← γ.objectDegrees_iso (fusionUnitClassRepIso k),γ.objectDegrees_rep,γ.degree_unit]

theorem objectDegrees_nonempty_iff (X : C) :
    (γ.objectDegrees X).Nonempty ↔ ¬ IsZero X := by
  constructor
  · rintro ⟨_,i,⟨f,ne⟩,_⟩ h
    exact ne (h.eq_of_tgt _ _)
  · intro h
    by_contra empty
    apply h
    apply (IsZero.iff_id_eq_zero _).mpr
    apply FusionCenter.hom_ext_from_simple k
    intro i f
    rw [Category.comp_id,comp_zero]
    exact by_contra fun ne => empty ⟨_,i,⟨f,ne⟩,rfl⟩

@[simp] theorem objectDegrees_zero : γ.objectDegrees (0 : C) = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun h => (γ.objectDegrees_nonempty_iff _).mp h (isZero_zero C)

theorem objectDegrees_biproduct {I : Type*} (X : I → C) [HasBiproduct X] :
    γ.objectDegrees (⨁ X) = ⋃ i, γ.objectDegrees (X i) := by
  apply Set.Subset.antisymm _ (Set.iUnion_subset fun i => γ.objectDegrees_mono (biproduct.ι X i))
  rintro _ ⟨a,⟨f,hf⟩,rfl⟩
  by_contra h
  apply hf
  apply biproduct.hom_ext
  intro i
  rw [zero_comp]
  exact by_contra fun ne => h (Set.mem_iUnion.mpr ⟨i,a,⟨_,ne⟩,rfl⟩)

theorem objectDegrees_coarsen {H : Type*} [Group H] (p : G →* H) (X : C) :
    (γ.coarsen p).objectDegrees X = p '' γ.objectDegrees X := by
  unfold objectDegrees
  rw [Set.image_image]
  rfl

/-- Homogeneous images transport the whole degree set by the grading
homomorphism, including when it identifies several degrees. -/
theorem objectDegrees_map {H : Type*} [Group H] (p : G →* H)
    {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D] [Fintype (SimpleClass D)]
    (δ : FusionGrading l D H) (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (graded : ∀ i, δ.component l D (p (γ.degree i)) (F.obj i.rep)) (X : C) :
    δ.objectDegrees (F.obj X) = p '' γ.objectDegrees X := by
  rw [← γ.objectDegrees_coarsen p]
  ext g
  rw [δ.mem_objectDegrees_iff,(γ.coarsen p).mem_objectDegrees_iff,
    δ.homogeneousPart_fpDim_map (γ.coarsen p) F graded]

/-- All ordered products occur, since the convolution has nonnegative
terms and a pair of nonzero summands gives a positive contribution. -/
theorem objectDegrees_tensor (X Y : C) :
    γ.objectDegrees (X ⊗ Y) = γ.objectDegrees X * γ.objectDegrees Y := by
  let := Fintype.ofFinite γ.support
  have nn (g : G) (Z : C) : 0 ≤ fusionFPDim k (γ.homogeneousPart g Z).obj :=
    TensorCategory.FrobeniusPerron.FPdim_nonneg _
  ext g
  rw [γ.mem_objectDegrees_iff,γ.homogeneousPart_fpDim_tensor,
    Finset.sum_pos_iff_of_nonneg (fun a _ => mul_nonneg (nn _ _) (nn _ _)),Set.mem_mul]
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨a.val,(γ.mem_objectDegrees_iff _ _).mpr (pos_of_mul_pos_left h (nn _ _)),
      a.val⁻¹ * g,(γ.mem_objectDegrees_iff _ _).mpr (pos_of_mul_pos_right h (nn _ _)),
      mul_inv_cancel_left _ _⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨⟨a,γ.objectDegrees_subset_support X ha⟩,Finset.mem_univ _,
      mul_pos ((γ.mem_objectDegrees_iff _ _).mp ha) ?_⟩
    change 0 < fusionFPDim k (γ.homogeneousPart (a⁻¹ * (a * b)) Y).obj
    rw [inv_mul_cancel_left]
    exact (γ.mem_objectDegrees_iff _ _).mp hb

/-- A nonzero map to a homogeneous object detects its degree in the
source. -/
theorem mem_objectDegrees_of_nonzero {g : G} {X Y : C} (h : γ.component k C g Y)
    {f : X ⟶ Y} (hf : f ≠ 0) : g ∈ γ.objectDegrees X := by
  by_contra absent
  apply hf
  apply FusionCenter.hom_ext_from_simple k
  intro i u
  rw [comp_zero]
  by_contra n
  have nu : u ≠ 0 := fun z => n (by rw [z,zero_comp])
  exact absent ⟨i,⟨u,nu⟩,h i ⟨_,n⟩⟩

/-- An exact pairing identifies the two sets of degrees under inversion.
No pivotal structure is needed. -/
theorem objectDegrees_pairing (X Y : C) [ExactPairing X Y] :
    γ.objectDegrees Y = (γ.objectDegrees X)⁻¹ := by
  have unit : γ.component k C 1 (𝟙_ C) :=
    (γ.component_iff_objectDegrees _ _).mpr γ.objectDegrees_unit.subset
  ext g
  rw [Set.mem_inv]
  constructor
  · rintro ⟨i,⟨f,hf⟩,rfl⟩
    let E := tensorRightHomLinearEquiv k i.rep X Y (𝟙_ C)
    have n : E.symm (f ≫ (λ_ Y).inv) ≠ 0 := by
      intro h
      have t := congrArg E h
      simp at t
      exact hf t
    have m := γ.mem_objectDegrees_of_nonzero unit n
    rw [γ.objectDegrees_tensor,γ.objectDegrees_rep,Set.mem_mul] at m
    obtain ⟨a,ha,b,hb,e⟩ := m
    rw [Set.mem_singleton_iff] at ha
    rwa [← ha,← eq_inv_of_mul_eq_one_right e]
  · rintro ⟨i,⟨f,hf⟩,hi⟩
    let E := tensorLeftHomLinearEquiv k i.rep X Y (𝟙_ C)
    have n : E.symm (f ≫ (ρ_ X).inv) ≠ 0 := by
      intro h
      have t := congrArg E h
      simp at t
      exact hf t
    have m := γ.mem_objectDegrees_of_nonzero unit n
    rw [γ.objectDegrees_tensor,γ.objectDegrees_rep,Set.mem_mul] at m
    obtain ⟨a,ha,b,hb,e⟩ := m
    rw [Set.mem_singleton_iff,hi] at hb
    rw [hb,mul_inv_eq_one] at e
    exact e ▸ ha

@[simp] theorem objectDegrees_rightDual (X : C) :
    γ.objectDegrees (Xᘁ : C) = (γ.objectDegrees X)⁻¹ :=
  γ.objectDegrees_pairing X _

@[simp] theorem objectDegrees_leftDual (X : C) :
    γ.objectDegrees (ᘁX : C) = (γ.objectDegrees X)⁻¹ := by
  rw [γ.objectDegrees_pairing (ᘁX : C) X,inv_inv]

/-- One degree of the second factor suffices to recover the degree
of the first factor from a homogeneous tensor product. -/
theorem component_of_tensor_mem_right {g b : G} {X Y : C}
    (h : γ.component k C g (X ⊗ Y)) (hb : b ∈ γ.objectDegrees Y) :
    γ.component k C (g * b⁻¹) X := by
  rw [γ.component_iff_objectDegrees,γ.objectDegrees_tensor] at h
  apply (γ.component_iff_objectDegrees _ _).mpr
  exact fun _ ha => eq_mul_inv_iff_mul_eq.mpr (h (Set.mul_mem_mul ha hb))

theorem component_of_mem_left_tensor {g a : G} {X Y : C}
    (h : γ.component k C g (X ⊗ Y)) (ha : a ∈ γ.objectDegrees X) :
    γ.component k C (a⁻¹ * g) Y := by
  rw [γ.component_iff_objectDegrees,γ.objectDegrees_tensor] at h
  apply (γ.component_iff_objectDegrees _ _).mpr
  exact fun _ hb => eq_inv_mul_iff_mul_eq.mpr (h (Set.mul_mem_mul ha hb))

end CatLib.FusionGrading
