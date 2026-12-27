/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:34:55 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BurnsideTransfer
public import CatLib.FusionCategory.Symmetric.DeligneGeneral
public import CatLib.FusionCategory.Symmetric.NaturalDimension
public import CatLib.FusionCategory.Symmetric.TannakianSubcategory

/-! # Transport of Tannakian subcategories

Transport the simple labels and use invariance of the integral Drinfeld
traces to detect positivity of the inherited symmetry. Deligne's criterion
then gives a fiber functor over the original ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.CommonBraidedForm
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type*} {l : Type} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
    {C : Type*} {D : Type 1} [Category* C] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D] (r : CommonBraidedForm k l C D)

/-- Pull back a fusion subcategory along the correspondence of simples. -/
def pull (S : ClosedSimpleClasses l D) : ClosedSimpleClasses k C :=
  .ofTensorClosed k (fun i => S.mem (r.labels i)) (by rw [r.unit]; exact S.unit)
    (fun i j t hi hj nz => S.mul _ _ _ hi hj (by rwa [← r.multiplicity]))

theorem fpDim_pull [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (S : ClosedSimpleClasses l D) : (r.pull S).fpDim = S.fpDim := by
  rw [ClosedSimpleClasses.fpDim_eq_sum,ClosedSimpleClasses.fpDim_eq_sum,
    Finset.sum_filter,Finset.sum_filter]
  apply Fintype.sum_equiv r.labels
  intro i
  simp only [r.fpDim]
  rfl

/-- A pairwise centralizing set of simples generates a symmetric subcategory. -/
private theorem symmetric_labels [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    (sym : ∀ i j : SimpleClass C, S.mem i → S.mem j → Centralizes i.rep j.rep) :
    S ≤ S.centralizer := by
  intro i hi Y hY
  apply Centralizes.symm
  suffices braidedCentralizer (fun X => X = i.rep) Y from this i.rep rfl
  rw [← centralizerClasses_property k]
  intro j hj X hX
  subst X
  exact sym j i (hY j hj) hi

variable [CharZero k] [CharZero l]
include r

/-- The Tannakian alternative is preserved by a change of algebraically
closed field, using the given braided realization. -/
theorem tannakian (h : HasNontrivialTannakianSubcategory l D) :
    HasNontrivialTannakianSubcategory k C := by
  obtain ⟨A,cat,fus,tan,large,⟨j⟩⟩ := h
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype l D
  let := SimpleClass.fintype l A
  let := j.ff.faithful
  let T := FusionImage.classes l j.F j.ff
  let S := r.pull T
  have gt : 1 < S.fpDim := by
    rw [show S = r.pull _ from rfl, r.fpDim_pull, FusionImage.fpDim]
    exact large
  have sym : S ≤ S.centralizer := by
    apply symmetric_labels
    intro i t hi ht
    obtain ⟨X,⟨a⟩⟩ := (show j.F.essImage (r.labels i).rep from hi)
    obtain ⟨Y,⟨b⟩⟩ := (show j.F.essImage (r.labels t).rep from ht)
    have c := (centralizes_map_iff j.F X Y).mpr (centralizes_of_symmetric X Y)
    exact (r.centralizes i t).mpr (((c.of_mono_right b.inv).symm.of_mono_right a.inv).symm)
  let : SymmetricCategory S.Category := by
    refine { symmetry := ?_ }
    intro X Y
    apply ObjectProperty.hom_ext
    have hx := (ClosedSimpleClasses.property_le_iff _ _).mpr sym X.obj X.property
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property] at hx
    exact hx Y.obj Y.property
  let := SymmetricFusionCategory.ofExisting k S.Category
  refine ⟨S.Category,inferInstance,inferInstance,IsPositiveSymmetricOver.isTannakian ?_,gt,
    ⟨{ F := S.property.ι, ff := S.property.fullyFaithfulι }⟩⟩
  intro v
  let i := (S.simpleEquiv v).val
  obtain ⟨X,⟨a⟩⟩ := (show j.F.essImage (r.labels i).rep from (S.simpleEquiv v).property)
  obtain ⟨n,hn⟩ := tan.symmetricDimension_nat X
  rw [symmetricDimension_eq_drinfeldDimension] at hn
  have d : drinfeldDimension l (r.labels i).rep = n := by
    have eq : drinfeldDimension l (j.F.obj X) = drinfeldDimension l (r.labels i).rep :=
      quantumDimension_conjugate l a _ _ (drinfeldIso_natural a.hom)
    rw [← eq,drinfeldDimension_map,hn]
  have a' := S.underlyingRepIso v
  have eq : drinfeldDimension k i.rep = drinfeldDimension k v.rep.obj :=
    quantumDimension_conjugate k a' _ _ (drinfeldIso_natural a'.hom)
  refine ⟨n,?_⟩
  rw [symmetricDimension_eq_drinfeldDimension, ← drinfeldDimension_map k S.property.ι]
  change drinfeldDimension k v.rep.obj = _
  rw [← eq]
  simpa using (r.drinfeld_int i n).mpr (by simpa using d)

end CatLib.CommonBraidedForm
