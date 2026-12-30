/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:18:48 +08:00
-/
module

public import CatLib.FusionCategory.MugerGeneration
public import CatLib.FusionCategory.Dimension.IntrinsicNonzero
public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import CatLib.TensorCategory.Nondegenerate
public import CatLib.TensorCategory.DeligneTensorLift
import CatLib.TensorCategory.DoubleCentralizerBraided
import CatLib.TensorCategory.NondegenerateFactorization.Theorems
import CatLib.TensorCategory.ModularFactorization.Theorems
public import CatLib.FusionCategory.SubcategoryProduct
public import CatLib.CategoryTheory.Semisimple.DeligneEquivalence
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # Müger decomposition

Tensor multiplication exhibits a braided fusion category as the Deligne
product of a nondegenerate fusion subcategory and its centralizer.
See EGNO, *Tensor Categories*, Theorem 8.21.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open scoped Classical

namespace CatLib.TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [BraidedFusionCategory k C]

/-- The normalized loop criterion needs only nonvanishing of the intrinsic
dimension. A ribbon structure and characteristic zero are unnecessary. -/
theorem isNondegenerate_iff_isMugerNondegenerate_of_ne_zero (nz : globalDim k C ≠ 0) :
    IsNondegenerate k C ↔ IsMugerNondegenerate C := by
  let := AdmitsFusion.ofExisting k C
  exact (isNondegenerate_iff_hasTrivialMugerCenter_of_ne_zero k nz).trans
    hasTrivialMugerCenter_iff_isMugerNondegenerate

/-- The normalized loop and Müger criteria agree in all characteristics. -/
theorem isNondegenerate_iff_isMugerNondegenerate :
    IsNondegenerate k C ↔ IsMugerNondegenerate C := by
  let := AdmitsFusion.ofExisting k C
  have nz : HasTrivialMugerCenter C → globalDim k C ≠ 0 := fun h =>
    FusionCategory.intrinsicDim_ne_zero_of_nondegenerate k
      (hasTrivialMugerCenter_iff_isMugerNondegenerate.mp h)
  exact (isNondegenerate_iff_hasTrivialMugerCenter_of_nonvanishing k nz).trans
    hasTrivialMugerCenter_iff_isMugerNondegenerate

end CatLib.TensorCategory

namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C) (nd : IsMugerNondegenerate S.Category)

/-- Multiplication on the subcategory and its centralizer. -/
abbrev multiplication : S.Category × S.centralizer.Category ⥤ C :=
  S.property.ι.prod S.centralizer.property.ι ⋙ tensor C

omit [Fintype (SimpleClass C)] in
/-- The braiding on multiplication is componentwise because the two factors centralize. -/
theorem isProdBraided_multiplication : TensorCategory.IsProdBraided S.multiplication :=
  TensorCategory.isProdBraided_prod_comp_tensor _ _ fun X Y =>
    ((congrFun (centralizerClasses_property k S.property) Y.obj).mp Y.property X.obj X.property).symm

section
attribute [local instance] productBraiding

omit [Fintype (SimpleClass C)] in
theorem multiplication_braided (X Y : S.Category × S.centralizer.Category) :
    Functor.LaxMonoidal.μ S.multiplication X Y ≫ S.multiplication.map (β_ X Y).hom =
      (β_ (S.multiplication.obj X) (S.multiplication.obj Y)).hom ≫
        Functor.LaxMonoidal.μ S.multiplication Y X :=
  S.isProdBraided_multiplication X.1 Y.1 X.2 Y.2

/-- Tensor multiplication is braided for the componentwise braiding on the two factors. -/
@[instance_reducible] def multiplicationBraided : S.multiplication.Braided :=
  S.isProdBraided_multiplication.braided

end

/-- A modular subcategory splits off for any ambient ribbon, even in
positive characteristic and without modularity of the ambient category. -/
theorem isDeligneProduct_multiplication_of_modular (r : RibbonStructure C)
    (h : (S.restrictRibbon r).IsModular k) :
    TensorCategory.IsDeligneProduct k S.multiplication := by
  unfold multiplication Category centralizer
  rw [centralizerClasses_property]
  exact ((S.isModularSubcategory_iff r).mpr h).isDeligneProduct (r.premodular k)
    (fun X _ => split_of_isAlgClosed C k X)

include nd in
theorem simple_multiplication (a : SimpleClass S.Category) (b : SimpleClass S.centralizer.Category) :
    Simple (a.rep.obj ⊗ b.rep.obj) := by
  let := S.simple_underlying a.rep
  let := S.centralizer.simple_underlying b.rep
  exact simple_tensorProduct (eq_unit_of_mem_centralizer nd) a.rep.property b.rep.property

/-- The simple class of a product of simples from the two factors. -/
def multiplicationLabel (p : SimpleClass S.Category × SimpleClass S.centralizer.Category) : SimpleClass C :=
  @SimpleClass.of _ _ _ _ (S.simple_multiplication nd p.1 p.2)

/-- The representative of a product label is isomorphic to the actual tensor product. -/
def multiplicationRepIso (a : SimpleClass S.Category) (b : SimpleClass S.centralizer.Category) :
    (S.multiplicationLabel nd (a,b)).rep ≅ a.rep.obj ⊗ b.rep.obj :=
  @SimpleClass.repOfIso _ _ _ _ (S.simple_multiplication nd a b)

section
attribute [local instance] fusionCategory
open scoped TensorProduct

include nd in
/-- A nondegenerate subcategory splits off in every characteristic.
The ambient and complementary factors have equivalent normalized loop criteria. -/
theorem multiplication_factorization :
    TensorCategory.IsDeligneProduct k S.multiplication ∧
      (TensorCategory.IsNondegenerate k C ↔ TensorCategory.IsNondegenerate k S.centralizer.Category) := by
  let := AdmitsFusion.ofExisting k C
  let := BraidedFusionCategory.ofExisting k S.Category
  obtain ⟨⟨h, -⟩, h'⟩ := TensorCategory.isDeligneProduct_tensor_centralizer_of_isNondegenerate S.property
    ((TensorCategory.isNondegenerate_iff_isMugerNondegenerate k S.Category).mpr nd)
  suffices ∀ (Q : ObjectProperty C) [Q.IsMonoidal], Q = braidedCentralizer S.property →
      TensorCategory.IsDeligneProduct k ((S.property.ι.prod Q.ι) ⋙ tensor C) ∧
        (TensorCategory.IsNondegenerate k C ↔ TensorCategory.IsNondegenerate k Q.FullSubcategory) from
    this S.centralizer.property (centralizerClasses_property k S.property)
  rintro _ _ rfl
  exact ⟨h, h'⟩

include nd in
/-- R160 on all Hom spaces, also in positive characteristic. -/
theorem multiplication_homEquiv
    (X X' : S.Category) (Y Y' : S.centralizer.Category) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (X.obj ⊗ Y.obj ⟶ X'.obj ⊗ Y'.obj),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = f.hom ⊗ₘ g.hom :=
  (S.multiplication_factorization nd).1.exists_homEquiv X X' Y Y'

theorem multiplicationLabel_bijective :
    Function.Bijective (S.multiplicationLabel nd) := by
  let := AdmitsMultifusion.ofExisting k S.Category
  let := AdmitsMultifusion.ofExisting k S.centralizer.Category
  exact (S.multiplication_factorization nd).1.bijective_simplePairs
    (fun p => S.simple_multiplication nd p.1 p.2)

theorem multiplicationLabel_injective : Function.Injective (S.multiplicationLabel nd) :=
  (S.multiplicationLabel_bijective nd).1

/-- Every ambient simple is uniquely the product of one simple from each
factor, with no constraint on the object and morphism universes. -/
def multiplicationEquiv : SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C :=
  Equiv.ofBijective _ (S.multiplicationLabel_bijective nd)

theorem multiplicationLabel_bijective_of_nonzero (_nz : TensorCategory.globalDim k S.Category ≠ 0) :
    Function.Bijective (S.multiplicationLabel nd) :=
  S.multiplicationLabel_bijective nd

abbrev multiplicationEquivOfNonzero (_nz : TensorCategory.globalDim k S.Category ≠ 0) :
    SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C :=
  S.multiplicationEquiv nd

attribute [local instance] FusionCenter.centerRigid in
abbrev multiplicationEquivOfCenter [IsFusionCategory k (Center S.Category)] :
    SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C :=
  S.multiplicationEquiv nd

end

end

attribute [local instance] fusionCategory productBraiding
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- Tensor multiplication restricted to the two full fusion subcategories is separately
linear and right exact. -/
def multiplicationBilinear : RightExactBilinearFunctor k S.Category S.centralizer.Category C :=
  (MultiringCategory.tensorBilinear k C).precompose
    ⟨S.property.ι, S.exactInclusion.2, inferInstance⟩
    ⟨S.centralizer.property.ι, S.centralizer.exactInclusion.2, inferInstance⟩

/-- Specialization of the label equivalence to the universes of the Deligne product. -/
abbrev multiplicationEquivOver (nd : IsMugerNondegenerate S.Category) :
    SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C :=
  S.multiplicationEquiv nd

variable (nd : IsMugerNondegenerate S.Category)
  {Q : Type (u+1)} [CategoryTheory.Category.{u} Q] [Abelian Q] [Linear k Q]
  (T : DeligneTensorProduct.{u,u+1} k S.Category S.centralizer.Category Q)

/-- R508 applies already to a premodular ambient category if the given
subcategory is modular. The functor is the specified Deligne lift. -/
theorem isEquivalence_multiplicationLift_of_modular (r : RibbonStructure C)
    (h : (S.restrictRibbon r).IsModular k) : (T.lift S.multiplicationBilinear).obj.IsEquivalence :=
  (T.isDeligneProduct_iff_isEquivalence_lift_of_multifusion S.multiplicationBilinear).mp
    (S.isDeligneProduct_multiplication_of_modular r h)

include nd in
/-- The functor on the Deligne product induced by tensor multiplication is an equivalence. -/
theorem isEquivalence_multiplicationLift : (T.lift S.multiplicationBilinear).obj.IsEquivalence := by
  let a := DeligneTensorProduct.labelEquiv k S.Category
  let b := DeligneTensorProduct.labelEquiv k S.centralizer.Category
  exact T.isEquivalence_lift_of_simplePairs S.multiplicationBilinear a b
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k) (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) ((a.prodCongr b).trans (S.multiplicationEquiv nd))
    (fun i j => (S.multiplicationRepIso nd (a i) (b j)).symm)

/-- The categorical equivalence induced by multiplication. -/
def decomposition : Q ≌ C :=
  letI := S.isEquivalence_multiplicationLift nd T
  (T.lift S.multiplicationBilinear).obj.asEquivalence

/-- The Deligne product equipped with the tensor structure induced by multiplication. -/
abbrev DecompositionProduct := Monoidal.Transported (S.decomposition nd T).symm

/-- Müger decomposition as a braided equivalence. -/
abbrev braidedDecomposition : S.DecompositionProduct nd T ≌ C :=
  (Monoidal.equivalenceTransported (S.decomposition nd T).symm).symm

instance : (S.braidedDecomposition nd T).functor.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (S.decomposition nd T).symm).inverse.Braided
instance : (S.braidedDecomposition nd T).inverse.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (S.decomposition nd T).symm).functor.Braided

/-- The exterior bifunctor into the monoidal Deligne model. -/
abbrev decompositionExterior : S.Category × S.centralizer.Category ⥤ S.DecompositionProduct nd T := T.tensor.obj

/-- Composing the exterior bifunctor with the equivalence gives tensor multiplication. -/
def decompositionIso : S.decompositionExterior nd T ⋙ (S.braidedDecomposition nd T).functor ≅ S.multiplication :=
  T.liftIso S.multiplicationBilinear

attribute [local instance] multiplicationBraided

/-- The exterior product is braided for the original componentwise tensor and braiding. -/
@[instance_reducible] def decompositionExteriorBraided : (S.decompositionExterior nd T).Braided := by
  let i : S.multiplication ⋙ (S.braidedDecomposition nd T).inverse ≅ S.decompositionExterior nd T :=
    Functor.isoWhiskerRight (S.decompositionIso nd T).symm _ ≪≫
      Functor.isoWhiskerLeft T.tensor.obj (S.decomposition nd T).unitIso.symm
  let := Functor.Monoidal.transport i
  let := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let h := Functor.LaxBraided.ofNatIso i
  exact { braided := h.braided }

end CatLib.ClosedSimpleClasses
