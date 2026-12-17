/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:12:23 +08:00
-/
module

public import CatLib.FusionRing.Grading.Generators
public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.GradedComponents
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Tensor generators and universal degrees

Natale, *Faithful simple objects, orders and gradings of fusion categories*,
Theorems 2.1, 4.1 and 4.7. The generator criterion only needs commutativity
of the fusion rules. A braiding gives this hypothesis automatically.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]

/-- A set of simple classes generates if the only tensor subcategory
containing its representatives is `⊤`. -/
def TensorGenerates (s : Set (SimpleClass C)) : Prop :=
  ∀ P : ObjectProperty C, IsTensorSubcategory P → (∀ i ∈ s, P i.rep) → P = ⊤

/-- A faithful object in Natale's terminology satisfies `C[X] = C`. -/
def IsTensorGenerator (X : C) : Prop :=
  tensorSerreClosure (fun Y => Y = X) = ⊤

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k
local notation "γ" => fusionUniversalGrading k C

/-- Based-ring generation of every label is equivalent to generating the
category under tensor products, duals, sums and subquotients. -/
theorem tensorGenerates_iff_generated (s : Set (SimpleClass C)) :
    TensorGenerates s ↔ ∀ i, (B).Generated s i := by
  constructor
  · intro h i
    let S := ClosedSimpleClasses.generated k s
    have e := h S.property S.isTensor (fun j hj => (S.simple_rep j).mpr (.of_mem hj))
    exact (S.simple_rep i).mp (by rw [e]; trivial)
  · intro h P hp hs
    apply top_unique
    intro X _
    exact (hp.iff_support k X).mpr (fun i _ => hp.of_generated k hs (h i))

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
include k in
/-- For a simple `X`, generation depends only on the singleton `{[X]}`. -/
theorem isTensorGenerator_iff_singleton (X : C) [Simple X] :
    IsTensorGenerator X ↔ TensorGenerates {SimpleClass.of X} := by
  constructor
  · intro h P hp hs
    have hx := hp.of_iso (SimpleClass.repOfIso X) (hs _ rfl)
    apply top_unique
    intro Y _
    have hy : tensorSerreClosure (fun Z => Z = X) Y := by
      rw [show tensorSerreClosure (fun Z => Z = X) = ⊤ from h]
      trivial
    exact hy P hp (hp.serre k) (by rintro _ rfl; exact hx)
  · intro h
    apply top_unique
    intro Y _ P hp _ hs
    have e := h P hp (by
      rintro i (rfl : i = SimpleClass.of X)
      exact hp.of_iso (SimpleClass.repOfIso X).symm (hs X rfl))
    rw [e]
    trivial

/-- Natale 4.1(ii). Simple generators map to generators of `U(C)`. -/
theorem TensorGenerates.closure_degrees {s : Set (SimpleClass C)} (h : TensorGenerates s) :
    Subgroup.closure ((γ).degree '' s) = ⊤ :=
  (B).closure_degrees_eq_top (fusionBasedRingData_isFusion k).2
    ((tensorGenerates_iff_generated k s).mp h)

/-- Natale 2.1 in generator form. Generation of degrees is sufficient
if the category is nilpotent and the Grothendieck ring is commutative. -/
theorem tensorGenerates_iff_degrees (nil : IsNilpotentFusion C)
    (comm : ∀ i j : SimpleClass C, fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) (s : Set (SimpleClass C)) :
    TensorGenerates s ↔ Subgroup.closure ((γ).degree '' s) = ⊤ :=
  (tensorGenerates_iff_generated k s).trans
    ((B).generated_iff_closure_degrees ((isNilpotentFusion_iff_basedRing k C).mp nil) comm s)

/-- Natale 2.1. A tensor subcategory meeting each universal component in
a simple object coincides with the nilpotent ambient category. -/
theorem IsTensorSubcategory.eq_top_of_meets_degrees {P : ObjectProperty C}
    (hp : IsTensorSubcategory P) (nil : IsNilpotentFusion C)
    (comm : ∀ i j : SimpleClass C, fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i)
    (meets : ∀ g, ∃ i : SimpleClass C, P i.rep ∧ (γ).degree i = g) : P = ⊤ := by
  have h : TensorGenerates {i : SimpleClass C | P i.rep} := by
    apply (tensorGenerates_iff_degrees k nil comm _).mpr
    apply top_unique
    intro g _
    exact Subgroup.subset_closure (meets g)
  exact h P hp (fun _ hi => hi)

/-- The degree of a faithful simple object generates `U(C)`. -/
theorem IsTensorGenerator.zpowers_degree {X : C} [Simple X] (h : IsTensorGenerator X) :
    Subgroup.zpowers ((γ).degree (SimpleClass.of X)) = ⊤ := by
  rw [Subgroup.zpowers_eq_closure, ← Set.image_singleton]
  exact ((isTensorGenerator_iff_singleton k X).mp h).closure_degrees k

/-- A braiding gives `[X][Y] = [Y][X]` on the simple basis. -/
theorem fusionClassBasis_comm [BraidedCategory C] (i j : SimpleClass C) :
    fusionClassBasis k i * fusionClassBasis k j = fusionClassBasis k j * fusionClassBasis k i := by
  rw [← fusionObjectClass_rep, ← fusionObjectClass_rep, ← fusionObjectClass_tensor,
    ← fusionObjectClass_tensor]
  exact fusionObjectClass_iso k (β_ _ _)

/-- In a braided nilpotent category every simple of generating degree
is faithful, regardless of its Frobenius–Perron dimension. -/
theorem isTensorGenerator_iff_zpowers_degree [BraidedCategory C] (nil : IsNilpotentFusion C)
    (X : C) [Simple X] :
    IsTensorGenerator X ↔ Subgroup.zpowers ((γ).degree (SimpleClass.of X)) = ⊤ := by
  rw [isTensorGenerator_iff_singleton k, tensorGenerates_iff_degrees k nil
    (fusionClassBasis_comm k), Set.image_singleton, Subgroup.zpowers_eq_closure]

/-- Natale 4.1 and 4.7. A braided nilpotent fusion category has a faithful
simple object exactly when its universal group is cyclic. -/
theorem exists_simple_tensorGenerator_iff_isCyclic [BraidedCategory C]
    (nil : IsNilpotentFusion C) :
    (∃ X : C, Simple X ∧ IsTensorGenerator X) ↔ IsCyclic (fusionUniversalGradingGroup k C) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  constructor
  · rintro ⟨X, hX, h⟩
    exact ⟨_, h.zpowers_degree k⟩
  · rintro ⟨g, hg⟩
    obtain ⟨i, rfl⟩ := fusionUniversalGrading_faithful k C g
    refine ⟨i.rep, inferInstance, (isTensorGenerator_iff_zpowers_degree k nil i.rep).mpr ?_⟩
    rwa [SimpleClass.of_rep]

end CatLib
