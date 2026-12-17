/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:49:30 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.FullSubcategory
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Ribbon.MonodromyTrace
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.TensorCategory.Semisimple.GradingSupport
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Ribbon fusion subcategories with finite simple support

In a semisimple tensor category, a finite set of simple classes containing
the unit and closed under duals and tensor constituents determines a full
ribbon fusion subcategory. The ambient category can have infinitely many
simple classes. Its trace and braiding compute the subcategory's Hopf links.
-/

@[expose] public section
noncomputable section
namespace CatLib.simpleSupport
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
  (S : Set (SimpleClass C)) (ss : ∀ X : C, IsFiniteSemisimple X)
local notation "P" => simpleSupport S
local notation "D" => ObjectProperty.FullSubcategory (simpleSupport S)

/-- The simple classes of the supported subcategory are the selected labels. -/
def labelEquiv (ss : ∀ X : C, IsFiniteSemisimple X) : S ≃ SimpleClass (D) :=
  letI (i : SimpleClass C) := projective_of_semisimple ss i.rep
  (simpleEquiv S).symm

/-- A representative in the full subcategory is the same ambient simple up to isomorphism. -/
def labelIso (i : S) : ((labelEquiv S ss i).rep).obj ≅ i.val.rep := by
  letI (j : SimpleClass C) := projective_of_semisimple ss j.rep
  let j := labelEquiv S ss i
  letI : Simple j.rep.obj := simple_underlying S j.rep
  have e : SimpleClass.of j.rep.obj = i.val :=
    congrArg Subtype.val ((simpleEquiv S).apply_symm_apply i)
  exact (SimpleClass.repOfIso j.rep.obj).symm ≪≫ eqToIso (congrArg SimpleClass.rep e)

variable [MonoidalCategory C] [RigidCategory C]

/-- Closure can be checked just on the ambient simple representatives.
Support of the tensor unit is equivalent to inclusion of its simple class. -/
structure Closed : Prop where
  unit : simpleSupport S (𝟙_ C)
  dual : ∀ i ∈ S, simpleSupport S (i.repᘁ : C)
  tensor : ∀ i ∈ S, ∀ j ∈ S, simpleSupport S (i.rep ⊗ j.rep)

section Range
variable {I : Type*} (f : I ↪ SimpleClass C) (V : I → C) (p : ∀ i, (f i).rep ≅ V i)

omit [MonoidalCategory C] [RigidCategory C] in
include p in
theorem range_mem (i : I) : simpleSupport (Set.range f) (V i) :=
  (simpleSupport (Set.range f)).prop_of_mono (p i).inv
    ((rep_iff _ _).mpr (Set.mem_range_self i))

omit [MonoidalCategory C] [RigidCategory C] in
include p in
/-- A decomposition in the given labels ensures support on those labels. -/
theorem range_mem_of_sum {X : C} {n : ℕ} (v : Fin n → I)
    (e : X ≅ ⨁ fun i => V (v i)) : simpleSupport (Set.range f) X :=
  (simpleSupport (Set.range f)).prop_of_mono e.hom
    (biproduct _ _ (fun i => range_mem f V p (v i)))

include p in
/-- Test closure directly on chosen representatives of an indexed family. -/
theorem Closed.ofRange (u : I) (unit : V u ≅ 𝟙_ C)
    (dual : ∀ i, ∃ j, Nonempty ((V i)ᘁ ≅ V j))
    (tensor : ∀ i j, simpleSupport (Set.range f) (V i ⊗ V j)) :
    Closed (Set.range f) where
  unit := (simpleSupport _).prop_of_mono unit.inv (range_mem f V p u)
  dual := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,⟨e⟩⟩ := dual i
    exact (simpleSupport _).prop_of_mono (e.symm ≪≫ dualIso (p i)).inv (range_mem f V p j)
  tensor := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (simpleSupport _).prop_of_mono ((p i) ⊗ᵢ (p j)).hom (tensor i j)

end Range

variable (h : Closed S) [MonoidalPreadditive C]

include ss h in
/-- The tensor product and unit are inherited from the ambient category. -/
theorem monoidal : (P).IsMonoidal where
  prop_unit := h.unit
  prop_tensor X Y hx hy := tensor_of_reps (ss X) (ss Y) hx hy h.tensor

variable [BraidedCategory C]

include ss h in
theorem dual_closed {X : C} (hx : (P) X) : (P) (ᘁX) ∧ (P) Xᘁ := by
  have hr := rightDual_of_reps (ss X) hx h.dual
  let e : (ᘁX : C) ≅ (Xᘁ : C) := leftDualIso (LeftRigidCategory.leftDual X).exact
    (BraidedCategory.exactPairing_swap X (Xᘁ : C))
  exact ⟨(P).prop_of_mono e.hom hr, hr⟩

variable [Linear k C] [IsTensorCategory k C] [Finite S] (r : RibbonStructure C)

/-- Finiteness is only required on the selected set. -/
@[instance_reducible] def ribbonFusion (ss : ∀ X : C, IsFiniteSemisimple X) (h : Closed S)
    (r : RibbonStructure C) : RibbonFusionCategory k (D) := by
  letI (i : SimpleClass C) := projective_of_semisimple ss i.rep
  letI := monoidal S ss h
  letI := FullRibbonSubcategory.rigid (P) (dual_closed S ss h)
  letI : Finite (SimpleClass (D)) := Finite.of_equiv _ (labelEquiv S ss)
  letI : LocallyFinite k (D) := {
    hom_finite _ _ := FiniteDimensional.of_injective ((P).ι.mapLinearMap k) (P).ι.map_injective
    finite_length X := (semisimple S ss X).hasFiniteLength }
  letI : IsMultitensorCategory k (D) := {}
  letI := IsFusionCategory.ofSemisimple k (D) (semisimple S ss)
    ((bijective_algebraMap_end_map_iff k (P).ι (P).fullyFaithfulι (𝟙_ (D))).mp
      (IsTensorCategory.unit_scalars (k := k) (C := C)))
  letI := FusionCategory.ofExisting k (D)
  letI := BraidedFusionCategory.ofExisting k (D)
  exact PremodularCategory.ofRibbon k (FullRibbonSubcategory.ribbon (P) (dual_closed S ss h) r)

/-- The restricted twist is the given one on the underlying objects. -/
theorem twist (X : D) :
    letI := ribbonFusion k S ss h r
    ((RibbonCategory.ribbon (C := D)).θ.hom.app X).hom = r.θ.hom.app X.obj := rfl

/-- Every ribbon trace is computed in the ambient category. -/
theorem trace {X : D} (f : X ⟶ X) :
    letI := ribbonFusion k S ss h r
    ((RibbonCategory.ribbon (C := D)).trace f).asHom.hom = (r.trace f.hom).asHom := rfl

theorem trace_eq_smul_iff {X : D} (f : X ⟶ X) (a : k) :
    letI := ribbonFusion k S ss h r
    ((RibbonCategory.ribbon (C := D)).trace f).asHom = a • 𝟙 (𝟙_ (D)) ↔
      (r.trace f.hom).asHom = a • 𝟙 (𝟙_ C) := by
  let := ribbonFusion k S ss h r
  exact (P).ι.map_injective.eq_iff.symm


variable {I : Type*} (e : I ≃ S) (V : I → C) (p : ∀ i, (e i).val.rep ≅ V i)
  (a : k) (M : Matrix I I k)
  (links : ∀ i j, a • (r.trace (doubleBraiding (V i) (V j)).hom).asHom =
    M i j • 𝟙 (𝟙_ C))

include ss h p links in
/-- The ambient Hopf links are the categorical S-matrix on the selected labels. -/
theorem smul_sMatrix_eq :
    letI (i : SimpleClass C) := projective_of_semisimple ss i.rep
    letI := monoidal S ss h
    letI := ribbonFusion k S ss h r
    let f := e.trans (labelEquiv S ss)
    a • ((RibbonCategory.ribbon (C := D)).sMatrix k).submatrix f f = M := by
  let (i : SimpleClass C) := projective_of_semisimple ss i.rep
  let := monoidal S ss h
  let := ribbonFusion k S ss h r
  let R := RibbonCategory.ribbon (C := D)
  let f := e.trans (labelEquiv S ss)
  let E := TensorCategory.unitEndEquiv (C := D) (k := k)
  ext i j
  change a • E.symm (R.trace (doubleBraiding (f i).rep (f j).rep).hom) = M i j
  rw [← map_smul, E.symm_apply_eq]
  apply End.ext
  apply (P).ι.map_injective
  change a • (r.trace (doubleBraiding (f i).rep.obj (f j).rep.obj).hom).asHom =
    M i j • 𝟙 (𝟙_ C)
  exact (congrArg (fun z : End (𝟙_ C) => a • z.asHom)
    (r.trace_doubleBraiding_iso (labelIso S ss (e i) ≪≫ p i)
      (labelIso S ss (e j) ≪≫ p j))).trans (links i j)

variable [Fintype I] [DecidableEq I]

include ss h p links in
/-- An invertible matrix of scaled Hopf links establishes modularity. -/
theorem isModular_of_trace (hu : IsUnit M) :
    letI (i : SimpleClass C) := projective_of_semisimple ss i.rep
    letI := monoidal S ss h
    letI := ribbonFusion k S ss h r
    (RibbonCategory.ribbon (C := D)).IsModular k := by
  let (i : SimpleClass C) := projective_of_semisimple ss i.rep
  let := monoidal S ss h
  let := ribbonFusion k S ss h r
  let : Finite (SimpleClass (D)) := Finite.of_equiv _ (labelEquiv S ss)
  let := Fintype.ofFinite (SimpleClass (D))
  have nz := ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero
  rw [← smul_sMatrix_eq k S ss h r e V p a M links, Matrix.det_smul,
    Matrix.det_submatrix_equiv_self] at nz
  exact right_ne_zero_of_mul nz

/-- A modular tensor category on the supported full subcategory. -/
@[instance_reducible] def modular (hu : IsUnit M) : ModularTensorCategory k (D) :=
  letI (i : SimpleClass C) := projective_of_semisimple ss i.rep
  letI := monoidal S ss h
  letI := ribbonFusion k S ss h r
  ModularFusionCategory.ofModular k (isModular_of_trace k S ss h r e V p a M links hu)

end CatLib.simpleSupport
