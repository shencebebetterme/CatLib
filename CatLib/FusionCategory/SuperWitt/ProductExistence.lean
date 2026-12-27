/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:59:29 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.CentralReduction
public import CatLib.FusionCategory.SuperWitt.BaseChange
public import CatLib.FusionCategory.SuperWitt.OddLineLabels
public import CatLib.FusionCategory.SuperWitt.Anisotropic

/-!
# Products over sVec

In the ordinary Deligne product the two transparent odd lines are distinct.
The symmetric center is thus larger than sVec. De-equivariantization by
a nontrivial transparent Tannakian subcategory produces the required
complementary embeddings over sVec.

Part of the construction of representatives in quantum-topology 4934c65,
R0765, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

namespace DeligneTensorProduct
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]

/-- Transparency is preserved by the left factor of a Deligne product. -/
theorem leftFactor_transparent (V : C) (h : ∀ Y, Centralizes V Y)
    (W : FusionProduct k C D) : Centralizes ((leftFactor k C D).obj V) W := by
  let := BraidedFusionCategory.ofExisting k (FusionProduct k C D)
  suffices t : braidedCentralizer (⊤ : ObjectProperty (FusionProduct k C D))
      ((leftFactor k C D).obj V) from t W trivial
  apply (transparent_iff_simple k _).mpr
  intro i
  obtain ⟨v,w,⟨e⟩⟩ := exists_simple_pair k C D i
  exact ((centralizes_left_pair k C D V v.rep w.rep).mpr (h v.rep)).of_mono_right e.hom

/-- A nonunit simple of the first factor cannot come from the other factor. -/
theorem not_right_of_left (V : C) [Simple V] (ne : ¬ Nonempty (V ≅ 𝟙_ C)) :
    ¬ (rightFactor k C D).essImage ((leftFactor k C D).obj V) := by
  rintro ⟨W,⟨e⟩⟩
  let := FusionCategory.simpleUnit (C := C) k
  let := (leftFullyFaithful k C D).full
  let := (leftFullyFaithful k C D).faithful
  have z : ∀ f : V ⟶ 𝟙_ C, f = 0 := fun f => by
    by_contra a
    let := isIso_of_hom_simple a
    exact ne ⟨asIso f⟩
  let H := Mat_.embedding (LinearTensorProduct k C D)
  let X : LinearTensorProduct k C D := ⟨V,𝟙_ D⟩
  let Y : LinearTensorProduct k C D := ⟨𝟙_ C,W⟩
  obtain ⟨f,h⟩ := H.map_surjective (show H.obj X ⟶ H.obj Y from e.inv)
  have a : f = 0 := by
    clear h
    change (V ⟶ 𝟙_ C) ⊗[k] (𝟙_ D ⟶ W) at f
    induction f using TensorProduct.inductionOn with
    | tmul v w => rw [z v,TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha,hb,add_zero]
  rw [a,H.map_zero] at h
  apply id_nonzero V
  apply (leftFactor k C D).map_injective
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
  exact (e.inv_hom_id).symm.trans
    ((congrArg (· ≫ e.hom) h.symm).trans Limits.zero_comp)

end DeligneTensorProduct

namespace SuperWitt
variable (X Y : Model k)
local notation "P" => FusionProduct k X.C Y.C

/-- The transparent odd line from the left factor lies outside the
transparent copy of sVec supplied by the right factor. -/
theorem large_product_center [Fintype (SimpleClass P)] :
    letI := BraidedFusionCategory.ofExisting k P
    2 < (⊤ : ClosedSimpleClasses k P).centralizer.fpDim := by
  let := BraidedFusionCategory.ofExisting k P
  let := SimpleClass.fintype k (SVec k)
  let R := rightFactor k X.C Y.C
  let i := Y.base.F ⋙ R
  let fi := Y.base.ff.comp (rightFullyFaithful k X.C Y.C)
  let S := FusionImage.classes k i fi
  let Q := (⊤ : ClosedSimpleClasses k P).centralizer
  have h : S ≤ Q := by
    apply (ClosedSimpleClasses.property_le_iff ..).mp
    intro Z hz
    obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k i fi Z).mp hz
    unfold Q
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,ClosedSimpleClasses.property_top]
    have tr := (Y.base.transparent _).mp (Y.base.F.obj_mem_essImage V)
    exact fun W _ => ((rightFactor_transparent k X.C Y.C _ tr W).symm.of_mono_right e.inv).symm
  have ne : S ≠ Q := by
    intro he
    let f := X.base.F.obj (SVec.oddLine k)
    let := FusionCategory.simpleUnit (C := X.C) k
    let : Simple f := ((SVec.oddLine_invertible k).map X.base.F).simple
    have non : ¬ Nonempty (f ≅ 𝟙_ X.C) := by
      rintro ⟨e⟩
      exact SVec.oddLine_tensor_not_iso k X.base.F (𝟙_ X.C) (Centralizes.unit_left _).symm
        ⟨ρ_ _ ≪≫ e⟩
    have mem : S.property ((leftFactor k X.C Y.C).obj f) := by
      rw [he]
      unfold Q
      rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,ClosedSimpleClasses.property_top]
      have tr := (X.base.transparent _).mp (X.base.F.obj_mem_essImage (SVec.oddLine k))
      exact fun W _ => leftFactor_transparent k X.C Y.C f tr W
    obtain ⟨V,e⟩ := (FusionImage.property k i fi _).mp mem
    exact not_right_of_left k X.C Y.C f non ⟨Y.base.F.obj V,e⟩
  have gt := ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne h ne)
  rw [show S.fpDim = _ from FusionImage.fpDim k i fi, SVec.globalFPDim] at gt
  exact gt

/-- The product over sVec exists over every algebraically closed field of
characteristic zero, independently of the existence of modular extensions. -/
theorem exists_product : ∃ Z : Model k, Nonempty (Product X Y Z) := by
  let := BraidedFusionCategory.ofExisting k P
  let := SimpleClass.fintype k P
  obtain ⟨D,cat,fus,J,b,a,l,d⟩ :=
    exists_braided_quotient_of_large_center (C := P) (k := k) (large_product_center X Y)
  let F := leftFactor k X.C Y.C ⋙ J
  let G := rightFactor k X.C Y.C ⋙ J
  let i : LinearBraidedEmbedding k X.C D :=
    { F := F, ff := (TensorFunctor.full_of_superCenter X.base F).some }
  let j : LinearBraidedEmbedding k Y.C D :=
    { F := G, ff := (TensorFunctor.full_of_superCenter Y.base G).some }
  obtain ⟨s,p⟩ := exists_product_of_dimension i j
    (fun V T => (factors_centralize k X.C Y.C V T).map J)
    (d.trans_eq (DeligneTensorProduct.globalFPDim (ofFusion k X.C Y.C)))
  exact ⟨⟨D,s⟩,p⟩

/-- Every super-Witt class has a representative in the same universes. -/
theorem classOf_surjective_over : Function.Surjective (classOf (k := k)) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (relations k) x
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact ⟨sVec k, sVec_zero.trans (map_zero _).symm⟩
  | of X => exact ⟨X,rfl⟩
  | neg X _ => exact ⟨X.reverse, (reverse_class X).trans (map_neg _ _).symm⟩
  | add a b i j =>
    obtain ⟨X,hX⟩ := i
    obtain ⟨Y,hY⟩ := j
    obtain ⟨Z,⟨p⟩⟩ := exists_product X Y
    exact ⟨Z,by rw [← p.add,hX,hY,map_add]⟩

/-- Every super-Witt class admits a completely anisotropic representative. -/
theorem exists_anisotropic (x : SuperWittGroup k) :
    ∃ X : Model k, IsCompletelyAnisotropic k X.C ∧ classOf X = x := by
  obtain ⟨Y,rfl⟩ := classOf_surjective_over x
  obtain ⟨X,e,h⟩ := anisotropic_representative Y
  exact ⟨X,h,e.symm⟩

end SuperWitt
end CatLib
