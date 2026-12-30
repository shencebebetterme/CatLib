/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:22:00 +08:00
-/
module

public import CatLib.Modular.DataLift
public import CatLib.FusionCategory.CondensableAction

/-! # The group of marked modular-data automorphisms

A ribbon autoequivalence gives a permutation fixing the tensor unit and
preserving both matrices. The image consists precisely of permutations
which have actual lifts. The kernel consists of autoequivalences fixing
all simple isomorphism classes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    {r : RibbonStructure C} {s : RibbonStructure D}

namespace ModularDataEquiv

omit [IsAlgClosed k] in
@[ext] theorem ext {e f : ModularDataEquiv k r s} (h : e.labels = f.labels) : e = f := by
  rcases e with ⟨⟨a, _, _⟩, _⟩
  rcases f with ⟨⟨b, _, _⟩, _⟩
  cases (show a = b from h)
  rfl

omit [IsAlgClosed k] in
instance : Group (ModularDataEquiv k r r) where
  one := refl k r
  mul a b := b.trans a
  inv := symm
  mul_assoc _ _ _ := ext rfl
  one_mul _ := ext rfl
  mul_one _ := ext rfl
  inv_mul_cancel e := ext (Equiv.ext e.labels.symm_apply_apply)

omit [IsAlgClosed k] in
instance : MulAction (ModularDataEquiv k r r) (SimpleClass C) where
  smul e i := e.labels i
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [IsAlgClosed k] in
instance : FaithfulSMul (ModularDataEquiv k r r) (SimpleClass C) :=
  ⟨fun h => ext (Equiv.ext h)⟩

end ModularDataEquiv

namespace RibbonStructure

omit [IsAlgClosed k] in
theorem mem_ribbon_orbit (r t : RibbonStructure C) :
    t ∈ MulAction.orbit (BraidedAutEquivClass k C) r ↔ r.EquivalentOver k t := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, h⟩
    revert h
    refine Quotient.inductionOn a ?_
    exact fun F h => ⟨F, (BraidedAutEquivClass.of_smul_ribbon_iff F _ _).mp h⟩
  · rintro ⟨F, h⟩
    exact ⟨BraidedAutEquivClass.of F,
      (BraidedAutEquivClass.of_smul_ribbon_iff F _ _).mpr h⟩

variable (r)

theorem exists_data_action (a : r.autoSubgroup k) :
    ∃ e : ModularDataEquiv k r r, ∀ i : SimpleClass C, e.labels i = a • i := by
  obtain ⟨a, t⟩ := a
  change ∃ e : ModularDataEquiv k r r, ∀ i : SimpleClass C, e.labels i = a • i
  revert t
  refine Quotient.inductionOn a ?_
  intro F h
  exact ⟨ModularDataEquiv.ofPreservesTwist k r r F ((r.of_mem_autoSubgroup F).mp h),
    fun _ => rfl⟩

/-- The action on the unit-marked S and T data of the fixed ribbon. -/
def autoToData (k : Type*) [Field k] [IsAlgClosed k] {A : Type*} [Category* A]
    [BraidedFusionCategory k A] (u : RibbonStructure A) :
    u.autoSubgroup k →* ModularDataEquiv k u u where
  toFun a := (u.exists_data_action a).choose
  map_one' := by
    apply ModularDataEquiv.ext
    exact Equiv.ext fun i =>
      ((u.exists_data_action (1 : u.autoSubgroup k)).choose_spec i).trans (one_smul _ i)
  map_mul' a b := by
    apply ModularDataEquiv.ext
    apply Equiv.ext
    intro i
    change (u.exists_data_action (a * b)).choose.labels i =
      (u.exists_data_action a).choose.labels ((u.exists_data_action b).choose.labels i)
    rw [(u.exists_data_action _).choose_spec, (u.exists_data_action a).choose_spec,
      (u.exists_data_action b).choose_spec, mul_smul]

@[simp] theorem autoToData_labels (a : r.autoSubgroup k) (i : SimpleClass C) :
    (r.autoToData k a).labels i = a • i :=
  (r.exists_data_action a).choose_spec i

theorem mem_ker_autoToData (a : r.autoSubgroup k) :
    a ∈ (r.autoToData k).ker ↔ ∀ i : SimpleClass C, a • i = i := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h i
    rw [← r.autoToData_labels, h]
    rfl
  · intro h
    exact ModularDataEquiv.ext (Equiv.ext fun i => (r.autoToData_labels a i).trans (h i))

theorem mem_autoSubgroup_of_data (e : ModularDataEquiv k r r)
    (a : BraidedAutEquivClass k C) (h : a.simplePerm = e.labels) :
    a ∈ r.autoSubgroup k := by
  revert h
  exact Quotient.inductionOn a fun F h =>
    (r.of_mem_autoSubgroup F).mpr (e.preservesTwist_of_labels F h)

/-- The fiber consists exactly of monoidal isomorphism classes of lifts. -/
def fiberEquivLiftClass (e : ModularDataEquiv k r r) :
    {a : r.autoSubgroup k // r.autoToData k a = e} ≃ e.LiftClass where
  toFun a := ⟨a.val.val,Equiv.ext fun i => (r.autoToData_labels a.val i).symm.trans
    (congrArg (fun f => f.labels i) a.property)⟩
  invFun b :=
    let a : r.autoSubgroup k := ⟨b.val, r.mem_autoSubgroup_of_data e b.val b.property⟩
    ⟨a,ModularDataEquiv.ext (Equiv.ext fun i =>
      (r.autoToData_labels a i).trans (congrArg (fun f => f i) b.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mem_range_autoToData (e : ModularDataEquiv k r r) :
    e ∈ (r.autoToData k).range ↔ e.Lifts := by
  rw [← e.nonempty_liftClass, ← (r.fiberEquivLiftClass e).nonempty_congr]
  exact nonempty_subtype.symm

theorem simpleKernel_le_autoSubgroup :
    BraidedAutEquivClass.simpleKernel k C ≤ r.autoSubgroup k :=
  fun a h => r.mem_autoSubgroup_of_data 1 a
    (Equiv.ext ((BraidedAutEquivClass.mem_simpleKernel a).mp h))

/-- The kernel is independent of the choice of ribbon. -/
def kerEquivSimpleKernel :
    (r.autoToData k).ker ≃* BraidedAutEquivClass.simpleKernel k C where
  toFun a := ⟨a.val.val,(BraidedAutEquivClass.mem_simpleKernel _).mpr
    ((r.mem_ker_autoToData a.val).mp a.property)⟩
  invFun b :=
    let a : r.autoSubgroup k := ⟨b.val, r.simpleKernel_le_autoSubgroup b.property⟩
    ⟨a,(r.mem_ker_autoToData a).mpr ((BraidedAutEquivClass.mem_simpleKernel b.val).mp b.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem autoToData_injective_iff :
    Function.Injective (r.autoToData k) ↔
      FaithfulSMul (BraidedAutEquivClass k C) (SimpleClass C) := by
  rw [injective_iff_map_eq_one,faithfulSMul_iff]
  constructor
  · intro h b fix
    let a : r.autoSubgroup k := ⟨b,r.simpleKernel_le_autoSubgroup
      ((BraidedAutEquivClass.mem_simpleKernel b).mpr fix)⟩
    exact congrArg Subtype.val (h a ((r.mem_ker_autoToData a).mpr fix))
  · exact fun h a m => Subtype.ext (h a.val ((r.mem_ker_autoToData a).mp m))

theorem autoToData_injective [FaithfulSMul (BraidedAutEquivClass k C) (SimpleClass C)] :
    Function.Injective (r.autoToData k) :=
  r.autoToData_injective_iff.mpr inferInstance

end RibbonStructure
end CatLib
