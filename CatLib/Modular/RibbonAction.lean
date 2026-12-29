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

theorem autoToData_injective [FaithfulSMul (BraidedAutEquivClass k C) (SimpleClass C)] :
    Function.Injective (r.autoToData k) := by
  intro a b h
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := SimpleClass C)
  intro i
  exact (r.autoToData_labels a i).symm.trans
    ((congrArg (fun e => e.labels i) h).trans (r.autoToData_labels b i))

theorem mem_range_autoToData (e : ModularDataEquiv k r r) :
    e ∈ (r.autoToData k).range ↔ e.Lifts := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨a, t⟩ := a
    revert t
    refine Quotient.inductionOn a ?_
    intro F h
    exact ⟨F, (r.of_mem_autoSubgroup F).mp h,
      Equiv.ext fun i => (r.autoToData_labels (k := k) ⟨BraidedAutEquivClass.of F, h⟩ i).symm⟩
  · rintro ⟨F, t, h⟩
    let a : r.autoSubgroup k := ⟨BraidedAutEquivClass.of F, (r.of_mem_autoSubgroup F).mpr t⟩
    exact ⟨a, ModularDataEquiv.ext (Equiv.ext fun i =>
      (r.autoToData_labels a i).trans (congrArg (fun p => p i) h))⟩

end RibbonStructure
end CatLib
