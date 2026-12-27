/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:39:23 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.TensorCategory.FullSubcategory.Properties
public import CatLib.TensorCategory.ThickMonoidal
public import CatLib.CategoryTheory.Semisimple.SupportedObjects
import CatLib.TensorCategory.Semisimple.GradingSupport

/-! # Fusion subcategories on closed sets of simple classes -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ZeroObject Classical
set_option backward.isDefEq.respectTransparency false
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- A collection of simple classes closed under the operations generating
a fusion subcategory: the unit, duals, and all constituents of products. -/
structure ClosedSimpleClasses where
  mem : SimpleClass C → Prop
  unit : mem (fusionUnitClass k)
  dual : ∀ i, mem i → mem (fusionDualClass k i)
  mul : ∀ i j l, mem i → mem j → fusionMultiplicity k i.rep j.rep l.rep ≠ 0 → mem l

namespace ClosedSimpleClasses
open CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C} (S : ClosedSimpleClasses k C)

/-- The objects supported on the chosen simple classes. -/
def property : ObjectProperty C := simpleSupport S.mem
abbrev Category := S.property.FullSubcategory

/-- The simple labels of S, represented in the ambient category. -/
abbrev Label := {i : SimpleClass C // S.mem i}

instance : S.property.IsClosedUnderSubobjects :=
  inferInstanceAs (simpleSupport S.mem).IsClosedUnderSubobjects

instance : S.property.IsClosedUnderQuotients := by
  let (i : SimpleClass C) := FusionCategory.projective k i.rep
  exact inferInstanceAs (simpleSupport S.mem).IsClosedUnderQuotients

instance : S.property.ContainsZero :=
  inferInstanceAs (simpleSupport S.mem).ContainsZero

instance : S.property.IsClosedUnderFiniteProducts :=
  inferInstanceAs (simpleSupport S.mem).IsClosedUnderFiniteProducts

omit [IsAlgClosed k] in
theorem simple_rep (i : SimpleClass C) : S.property i.rep ↔ S.mem i :=
  simpleSupport.rep_iff S.mem i

omit [IsAlgClosed k] in
/-- Inclusion of the supported subcategory preserves simple objects. -/
theorem simple_underlying (A : S.Category) [Simple A] : Simple A.obj :=
  simpleSupport.simple_underlying S.mem A

/-- The simple classes are exactly the specified subset of ambient labels. -/
def simpleEquiv : SimpleClass S.Category ≃ S.Label := by
  let (i : SimpleClass C) := FusionCategory.projective k i.rep
  exact simpleSupport.simpleEquiv S.mem

variable [Fintype (SimpleClass C)]

instance : S.property.IsMonoidal where
  prop_unit := S.property.prop_of_iso (fusionUnitClassRepIso k) ((simple_rep S _).mpr S.unit)
  prop_tensor X Y hx hy := by
    refine simpleSupport.tensor_of_reps (IsMultifusionCategory.semisimple (k := k) X)
      (IsMultifusionCategory.semisimple (k := k) Y) hx hy ?_
    intro i hi j hj l f
    exact S.mul i j l hi hj ((Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr f).ne'

/-- The supported objects form a thick monoidal class. The same instance
provides the closure conditions for fusion and modular subcategories. -/
instance : TensorCategory.IsThickMonoidal S.property where
  of_retract e h := S.property.prop_of_mono e.i h
  prop_biprod := by
    intro X Y b hb hx hy
    exact S.property.prop_of_iso ((limit.isLimit _).conePointUniqueUpToIso hb.isLimit)
      (S.property.prop_prod X Y hx hy)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem rightDual_mem {X : C} (hx : S.property X) : S.property (Xᘁ : C) := by
  refine simpleSupport.rightDual_of_reps (IsMultifusionCategory.semisimple (k := k) X) hx ?_
  intro i hi
  let := simple_rightDual k i.rep
  exact S.property.prop_of_iso (SimpleClass.repOfIso (i.repᘁ : C)) ((S.simple_rep _).mpr (S.dual i hi))

omit [Fintype (SimpleClass C)] in
theorem leftDual_mem {X : C} (hx : S.property X) : S.property (ᘁX : C) := by
  obtain ⟨eq⟩ := semisimple_leftDual_iso_rightDual k (fun Y => IsMultifusionCategory.semisimple (k := k) Y) X
  exact S.property.prop_of_iso eq.symm (rightDual_mem S hx)

instance : RigidCategory (S.Category) where
  toRightRigidCategory := S.property.rightRigidFullSubcategory (fun _ => S.rightDual_mem)
  leftDual X := {
    leftDual := ⟨ᘁX.obj, S.leftDual_mem X.property⟩
    exact := @ObjectProperty.exactPairingFullSubcategory _ _ _ S.property _
      ⟨ᘁX.obj, S.leftDual_mem X.property⟩ X (LeftRigidCategory.leftDual X.obj).exact }

instance : MonoidalPreadditive (S.Category) :=
  monoidalPreadditive_of_faithful S.property.ι

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
private theorem supported_injective (X : S.Category) : Injective X := by
  let F := S.property.ι
  let : F.PreservesMonomorphisms := S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let := FusionCategory.projective k X.obj
  let : Injective (F.obj X) := injective_of_projective X.obj
  constructor
  intro Y Z a b _
  refine ⟨F.preimage (Injective.factorThru (F.map a) (F.map b)), F.map_injective ?_⟩
  simp [Injective.comp_factorThru]

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The inclusion of the supported objects preserves finite limits and colimits. -/
theorem exactInclusion : PreservesFiniteLimits S.property.ι ∧
    PreservesFiniteColimits S.property.ι := by
  let F := S.property.ι
  apply ((Functor.exact_tfae F).out 1 4).mp
  intro T hs
  let := supported_injective S T.X₁
  exact (hs.splittingOfInjective.map F).shortExact

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The label of a simple is the class of its underlying object. -/
theorem simpleEquiv_val (i : SimpleClass (S.Category)) :
    (simpleEquiv S i).val = @SimpleClass.of C _ _ i.rep.obj (simple_underlying S i.rep) := rfl

/-- The full subcategory supported on the specified labels is a fusion category. -/
instance fusion : IsFusionCategory k (S.Category) := by
  let (i : SimpleClass C) := FusionCategory.projective k i.rep
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let : FiniteAbelianCategory k S.Category := simpleSupport.finiteAbelian S.mem k ss
  let : MonoidalLinear k S.Category := MonoidalLinear.ofFaithful k S.property.ι
  let : IsMultitensorCategory k S.Category := {}
  let : Finite (SimpleClass S.Category) := Finite.of_equiv _ S.simpleEquiv.symm
  apply IsFusionCategory.ofSemisimple k S.Category (simpleSupport.semisimple S.mem ss)
  let U := 𝟙_ (S.Category)
  have scalar (r : k) : ((algebraMap k (End U) r).asHom).hom = (algebraMap k (End (𝟙_ C)) r).asHom := rfl
  obtain ⟨inj,sur⟩ := IsTensorCategory.unit_scalars (k := k) (C := C)
  refine ⟨fun r s e => inj (End.ext ((scalar r).symm.trans ((congrArg (fun z : End U => z.asHom.hom) e).trans (scalar s)))), ?_⟩
  intro f
  obtain ⟨r,hr⟩ := sur (End.of f.asHom.hom)
  exact ⟨r,End.ext (ObjectProperty.hom_ext _ ((scalar r).trans (congrArg End.asHom hr)))⟩

/-- The fusion category of objects supported on the closed set of simple labels,
with tensor product and duals inherited from the ambient category. -/
@[instance_reducible] def fusionCategory : FusionCategory k S.Category :=
  FusionCategory.ofExisting k S.Category

/-- The ambient representative of a subcategory label represents its underlying object. -/
def underlyingRepIso (i : SimpleClass S.Category) :
    (S.simpleEquiv i).1.rep ≅ i.rep.obj := by
  let := S.simple_underlying i.rep
  exact SimpleClass.repOfIso i.rep.obj

/-- The label inclusion sends the tensor unit to the ambient unit. -/
theorem unit_label : (S.simpleEquiv (fusionUnitClass k)).1 = fusionUnitClass k := by
  let := S.simple_underlying (fusionUnitClass (C := S.Category) k).rep
  let := FusionCategory.simpleUnit (C := C) k
  exact SimpleClass.of_eq_iff.mpr ⟨S.property.ι.mapIso (fusionUnitClassRepIso k)⟩

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- Fusion multiplicities restrict to the subcategory. -/
theorem multiplicity (i j l : SimpleClass S.Category) :
    fusionMultiplicity k i.rep j.rep l.rep =
    fusionMultiplicity k (S.simpleEquiv i).1.rep (S.simpleEquiv j).1.rep (S.simpleEquiv l).1.rep := by
  let F := S.property.ι
  let t : (l.rep ⟶ i.rep ⊗ j.rep) ≃ₗ[k] (F.obj l.rep ⟶ F.obj (i.rep ⊗ j.rep)) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective,F.map_surjective⟩
  exact t.finrank_eq.trans (fusionMultiplicity_congr k (S.underlyingRepIso i).symm
    (S.underlyingRepIso j).symm (S.underlyingRepIso l).symm)

end ClosedSimpleClasses
end CatLib
