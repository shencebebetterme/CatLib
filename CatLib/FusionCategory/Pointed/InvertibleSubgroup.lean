/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:41:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReflectInvertible
public import CatLib.CategoryTheory.Monoidal.FiniteInvertibleClasses
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory

/-! # Invertible classes carried by a fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (S : ClosedSimpleClasses k C)

/-- The subgroup of invertible classes supported on a fusion subcategory. -/
def unitSubgroup : Subgroup (Skeleton C)ˣ :=
  (Units.map (Skeleton.monoidHom S.property.ι)).range

/-- The inclusion identifies the group's intrinsic and ambient presentations. -/
def unitsEquiv : (Skeleton S.Category)ˣ ≃* S.unitSubgroup :=
  MonoidHom.ofInjective (injective_map_units S.property.ι S.property.fullyFaithfulι)

omit [IsAlgClosed k] in
@[simp] theorem unitsEquiv_val (u : (Skeleton S.Category)ˣ) :
    (S.unitsEquiv u).val = Units.map (Skeleton.monoidHom S.property.ι) u := rfl

theorem mem_unitSubgroup (u : (Skeleton C)ˣ) :
    u ∈ S.unitSubgroup ↔ S.property ((fromSkeleton C).obj u.val) := by
  rw [unitSubgroup, mem_map_units_range_iff]
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact S.property.prop_of_iso e X.property
  · exact fun h => ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩

theorem classOf_mem_unitSubgroup {X : C} (h : IsTensorInvertible X) :
    h.classOf ∈ S.unitSubgroup ↔ S.property X := by
  rw [mem_unitSubgroup]
  exact ⟨S.property.prop_of_iso (fromSkeletonToSkeletonIso X),
    S.property.prop_of_iso (fromSkeletonToSkeletonIso X).symm⟩

theorem unitSubgroup_mono {T : ClosedSimpleClasses k C} (h : S ≤ T) :
    S.unitSubgroup ≤ T.unitSubgroup := by
  intro x hx
  exact (T.mem_unitSubgroup x).mpr ((property_le_iff S T).mpr h _ ((S.mem_unitSubgroup x).mp hx))

omit [IsAlgClosed k] in
theorem subsingleton_units_iff :
    Subsingleton (Skeleton S.Category)ˣ ↔ S.unitSubgroup = ⊥ := by
  rw [S.unitsEquiv.toEquiv.subsingleton_congr]
  exact ⟨fun h => S.unitSubgroup.eq_bot_of_subsingleton, fun h => by rw [h]; infer_instance⟩

variable (k C) [Fintype (SimpleClass C)] in
theorem unitSubgroup_invertibles : (invertibles k C).unitSubgroup = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_unitSubgroup, invertibles_property]
  exact fun _ _ _ incl => incl _ (TensorIdentityAut.invertibleRepresentative x)

/-- A fusion subcategory contains no nontrivial invertibles exactly when
it has trivial intersection with the maximal pointed subcategory. -/
theorem unitSubgroup_eq_bot_iff :
    S.unitSubgroup = ⊥ ↔ invertibles k C ⊓ S = trivial k := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  constructor
  · intro h
    refine le_antisymm (fun i hi => ?_) (trivial_le _)
    have a : IsTensorInvertible i.rep := hi.1
    have m := (S.classOf_mem_unitSubgroup a).mpr ((S.simple_rep i).mpr hi.2)
    rw [h] at m
    exact (SimpleClass.eq_fusionUnitClass_iff k).mpr (a.classOf_eq_one_iff.mp m)
  · intro h
    apply bot_unique
    intro u hu
    obtain ⟨X, a, rfl⟩ := IsTensorInvertible.exists_rep u
    let := a.simple
    have mem := (S.classOf_mem_unitSubgroup a).mp hu
    have hi : (invertibles k C ⊓ S).mem (SimpleClass.of X) :=
      ⟨a.of_iso (SimpleClass.repOfIso X).symm, (S.simple_rep _).mp
        (S.property.prop_of_iso (SimpleClass.repOfIso X).symm mem)⟩
    rw [h] at hi
    obtain ⟨e⟩ := (SimpleClass.eq_fusionUnitClass_iff k (i := SimpleClass.of X)).mp hi
    exact a.classOf_eq_one_iff.mpr ⟨(SimpleClass.repOfIso X).symm ≪≫ e⟩

end CatLib.ClosedSimpleClasses
