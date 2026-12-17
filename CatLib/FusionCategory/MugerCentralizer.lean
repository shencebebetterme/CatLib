/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:10:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.TensorCategory.Braided.Fusion

/-! # The Müger centralizer as a fusion subcategory

For any collection of objects in a braided fusion category, its centralizer
is a full replete braided fusion subcategory. Its simple objects are precisely
the ambient simples that centralize the collection. See EGNO, §8.20.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The simple classes whose representatives centralize every member of `S`
are closed under duals and simple constituents of tensor products. -/
def centralizerClasses (S : ObjectProperty C) : ClosedSimpleClasses k C where
  mem i := braidedCentralizer S i.rep
  unit := (braidedCentralizer S).prop_of_iso (fusionUnitClassRepIso k).symm
    (fun X _ => Centralizes.unit_left X)
  dual i hi := by
    let := simple_rightDual k i.rep
    exact (braidedCentralizer S).prop_of_iso (SimpleClass.repOfIso (i.repᘁ : C)).symm
      (fun X hX => (hi X hX).dual_left)
  mul i j l hi hj nz := by
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hf
    exact (braidedCentralizer S).prop_of_mono f (fun X hX => (hi X hX).tensor_left (hj X hX))

/-- The supported full subcategory consists exactly of the objects satisfying the
double-braiding condition, including arbitrary finite direct sums of simples. -/
theorem centralizerClasses_property (S : ObjectProperty C) :
    (centralizerClasses k S).property = braidedCentralizer S := by
  funext X
  apply propext
  constructor
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k X
    let V (i : Fin n) := (v i).rep
    apply (braidedCentralizer S).prop_of_iso e.symm
    intro Z hZ
    apply Centralizes.symm
    apply Centralizes.biproduct_right V
    intro i
    have inj : biproduct.ι V i ≫ e.inv ≠ 0 := by
      intro hz
      have zero : biproduct.ι V i = 0 := (cancel_mono e.inv).mp (by simpa using hz)
      exact id_nonzero (V i) (by simpa [zero] using (biproduct.ι_π_self V i).symm)
    exact (h (v i) ⟨_, inj⟩ Z hZ).symm
  · rintro h i ⟨f, hf⟩
    let := mono_of_nonzero_from_simple hf
    exact (braidedCentralizer S).prop_of_mono f h

variable [Fintype (SimpleClass C)]

/-- The centralizer as a braided fusion category, using the inherited tensor product,
duals and braiding on the supported full subcategory. -/
@[instance_reducible] def centralizerBraidedFusionCategory (S : ObjectProperty C) :
    BraidedFusionCategory k (centralizerClasses k S).Category := by
  let := (centralizerClasses k S).fusionCategory
  exact BraidedFusionCategory.ofExisting k _

/-- The inclusion of the centralizer is a fully faithful braided tensor functor. -/
abbrev centralizerInclusionBraided (S : ObjectProperty C) :
    (centralizerClasses k S).property.ι.Braided := inferInstance

/-- The braiding on the fusion subcategory centralizing the whole category is symmetric. -/
instance : SymmetricCategory (centralizerClasses k (⊤ : ObjectProperty C)).Category where
  symmetry X Y := by
    apply ObjectProperty.hom_ext
    have hx := (congrFun (centralizerClasses_property k ⊤) X.obj).mp X.property
    exact hx Y.obj trivial

end CatLib
