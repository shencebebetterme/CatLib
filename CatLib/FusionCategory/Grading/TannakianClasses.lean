/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:31:57 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DisjointAdjoint
public import CatLib.FusionCategory.Symmetric.DeligneConsequences
public import CatLib.FusionCategory.Symmetric.TannakianSubcategory
public import CatLib.FusionCategory.Symmetric.DrinfeldTrace

/-! # Tannakian subcategories on the ambient simple labels -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The symmetry inherited by a self-centralizing or symmetric subcategory. -/
@[instance_reducible] def inheritedSymmetry (S : Sub) (sym : S ≤ S.centralizer) :
    SymmetricCategory S.Category where
  symmetry X Y := by
    apply S.property.hom_ext
    have h := (property_le_iff ..).mpr sym _ X.property
    rw [centralizer,centralizerClasses_property] at h
    exact h Y.obj Y.property

/-- A symmetric subcategory with positive inherited symmetry. This
formulation uses only the braiding of the ambient category. -/
def Tannakian (S : Sub) : Prop := S ≤ S.centralizer ∧
  ∀ X, S.property X → ∃ n : ℕ, drinfeldDimension k X = n

omit [Fintype (SimpleClass C)] in
theorem Tannakian.of_le {S T : Sub} (t : T.Tannakian) (le : S ≤ T) : S.Tannakian := by
  refine ⟨?_,fun X h => t.2 X ((property_le_iff ..).mpr le _ h)⟩
  exact le.trans (t.1.trans fun i hi X hx => hi X ((property_le_iff ..).mpr le _ hx))

variable [CharZero k]

theorem tannakian_iff (S : Sub) (sym : S ≤ S.centralizer) :
    S.Tannakian ↔ letI := S.inheritedSymmetry sym; IsTannakian k S.Category := by
  let := S.inheritedSymmetry sym
  rw [isTannakian_iff_symmetricDimension_nat_over]
  have d (X : S.Category) : symmetricDimension k X = drinfeldDimension k X.obj := by
    rw [symmetricDimension_eq_drinfeldDimension]
    exact (drinfeldDimension_map k S.property.ι X).symm
  constructor
  · intro h X
    rw [d]
    exact h.2 X.obj X.property
  · intro h
    refine ⟨sym,fun X hx => ?_⟩
    rw [← show symmetricDimension k (⟨X,hx⟩ : S.Category) = _ from d ⟨X,hx⟩]
    exact h _

theorem Tannakian.nontrivial {S : Sub} (h : S.Tannakian) (gt : 1 < S.fpDim) :
    HasNontrivialTannakianSubcategory k C := by
  let := S.inheritedSymmetry h.1
  let := SymmetricFusionCategory.ofExisting k S.Category
  exact ⟨S.Category,inferInstance,inferInstance,(S.tannakian_iff h.1).mp h,gt,
    ⟨{ F := S.property.ι, ff := S.property.fullyFaithfulι }⟩⟩

variable {D : Type*} [Category* D] [BraidedFusionCategory k D]
    (F : D ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.PreservesMonomorphisms] [F.Faithful]

omit [CharZero k] in
theorem Tannakian.comap {S : Sub} (h : S.Tannakian) : (S.comapTensor F).Tannakian := by
  constructor
  · intro i hi Y hy
    apply (centralizes_map_iff F i.rep Y).mp
    have a := (property_le_iff ..).mpr h.1 _ (show S.property (F.obj i.rep) from hi)
    rw [centralizer,centralizerClasses_property] at a
    exact a _ ((S.comapTensor_property F _).mp hy)
  · intro X hx
    rw [← drinfeldDimension_map k F X]
    exact h.2 _ ((S.comapTensor_property F X).mp hx)

omit [Fintype (SimpleClass C)] in
theorem tannakian_image {R : Type*} [Category* R] [SymmetricFusionCategory k R]
    (j : LinearBraidedEmbedding k R C) (tan : IsTannakian k R) :
    (FusionImage.classes k j.F j.ff).Tannakian := by
  constructor
  · intro i hi Y hy
    obtain ⟨X,⟨a⟩⟩ := (show j.F.essImage i.rep from hi)
    obtain ⟨Z,⟨b⟩⟩ := (FusionImage.property k j.F j.ff _).mp hy
    have c := (j.centralizes X Z).mpr (centralizes_of_symmetric X Z)
    exact ((c.of_mono_right b.inv).symm.of_mono_right a.inv).symm
  · intro X hx
    obtain ⟨Y,⟨e⟩⟩ := (FusionImage.property k j.F j.ff _).mp hx
    have eq : drinfeldDimension k (j.F.obj Y) = drinfeldDimension k X :=
      quantumDimension_conjugate k e _ _ (drinfeldIso_natural e.hom)
    rw [← eq,drinfeldDimension_map,← symmetricDimension_eq_drinfeldDimension]
    exact tan.symmetricDimension_nat _

end CatLib.ClosedSimpleClasses
