/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:19:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalIndex
public import CatLib.FusionCategory.Frobenius.LocalOrbitMass
public import CatLib.FusionCategory.Frobenius.LocalAdjointClasses
public import CatLib.FusionCategory.Dimension.Lagrange

/-! # Counting components after restriction (v3, following Corollary 10.4)

Index the components by the actual quotient of the simple labels. This
makes the mass independent of the choice of generator, including the
test for containment of its internal end.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open scoped Classical CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

universe v u w
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (E : ClosedSimpleClasses ℂ C)
    {M : Type w} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [FiniteAbelianCategory ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)

def restrictionSetoid : Setoid (SimpleClass M) := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  have ex : IsExactModuleAction E.Category M := fun _ _ _ => projective_of_semisimple ss _
  exact actionOrbitSetoid ℂ ex

abbrev Component := Quotient (restrictionSetoid E ss)

def componentMass (d : M → ℝ) (o : Component E ss) : ℝ :=
  (∑ i : SimpleClass M, if Quotient.mk (restrictionSetoid E ss) i = o then d i.rep ^ 2 else 0) /
    E.fpDim

omit [Nonempty (SimpleClass M)] in
include hd in
theorem componentMass_eq (J : M) [Simple J] :
    componentMass E ss d (Quotient.mk _ (SimpleClass.of J)) = normalizedMass E ss d J := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let P := orbit E.Category J
  obtain ⟨fin, _, underlying⟩ := orbitStructure E.Category ss J
  let := SimpleClass.fintype ℂ P.FullSubcategory
  change _ = mass (fun K : P.FullSubcategory => d K.obj) / E.fpDim
  rw [sum_supported P underlying (fun e => hd.iso e (ss _)), componentMass]
  congr 1
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [eq_comm, Quotient.eq]
  exact (simpleSupportIn_rep_iff {j | ActionReachable E.Category (SimpleClass.of J) j} i).symm

include hd irr norm in
/-- The test for mass one is the same at every simple of this orbit. -/
theorem componentMass_eq_one (J : M) [Simple J] {H : C} (a : ModuleInternalHom C J J H) :
    componentMass E ss d (Quotient.mk _ (SimpleClass.of J)) = 1 ↔ E.property H := by
  rw [componentMass_eq E hd ss]
  exact (normalizedMass_formula E hd irr ss norm J a).2

include hd irr norm in
theorem component_gap (o : Component E ss) :
    componentMass E ss d o = 1 ∨ 2 ≤ componentMass E ss d o := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep o
  have h := componentMass_eq E hd ss i.rep
  rw [SimpleClass.of_rep] at h
  rw [h]
  exact (normalizedMass_spectrum E hd irr ss norm _).gap

section
variable [Fintype (Component E ss)]

omit [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)] in
include norm in
theorem fpIndex_eq_component_sum :
    E.fpIndex = ∑ o : Component E ss, componentMass E ss d o := by
  rw [ClosedSimpleClasses.fpIndex, ← norm]
  simp only [componentMass, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp

include hd irr norm in
/-- The bound r+b, where b counts components of mass different from one.
By the internal-end criterion these are exactly the components where the
ambient internal end of a simple leaves the subcategory. -/
theorem component_count_bound :
    (Fintype.card (Component E ss) : ℝ) +
      (Finset.univ.filter fun o : Component E ss => componentMass E ss d o ≠ 1).card ≤ E.fpIndex := by
  rw [fpIndex_eq_component_sum E ss norm]
  have p (o : Component E ss) :
      1 + (if componentMass E ss d o ≠ 1 then (1 : ℝ) else 0) ≤ componentMass E ss d o := by
    split_ifs with h
    · simpa [one_add_one_eq_two] using (component_gap E hd irr ss norm o).resolve_left h
    simp [not_ne_iff.mp h]
  have b := Finset.sum_le_sum (s := Finset.univ) (fun o _ => p o)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at b
  simpa using b

include hd irr norm in
theorem small_index_all_one (small : E.fpIndex < Fintype.card (Component E ss) + (1 : ℝ)) :
    E.fpIndex = Fintype.card (Component E ss) ∧
      ∀ o : Component E ss, componentMass E ss d o = 1 := by
  have all (o : Component E ss) : componentMass E ss d o = 1 := by
    by_contra h
    have b := component_count_bound E hd irr ss norm
    have n : 1 ≤ (Finset.univ.filter fun i : Component E ss => componentMass E ss d i ≠ 1).card :=
      Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    exact small.not_ge ((add_le_add_right (by exact_mod_cast n) _).trans b)
  refine ⟨?_, all⟩
  rw [fpIndex_eq_component_sum E ss norm]
  simp [all]

end

local notation "sem" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

/-- The regular action has the minimum possible index precisely when
the subcategory contains the ambient adjoint part. -/
theorem fpIndex_lt_count_succ_iff :
    let := regularLinearModuleCategory (C := C) ℂ
    ∀ [Fintype (Component E sem)],
      E.fpIndex < Fintype.card (Component E sem) + (1 : ℝ) ↔
        E.fpIndex = Fintype.card (Component E sem) ∧ LocalChain.ambientAdjoint C ≤ E := by
  intro reg _
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  constructor
  · intro h
    have n := (fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))).symm
    obtain ⟨e, one⟩ := small_index_all_one E (regular_vector C) (regular_ind C) sem n h
    refine ⟨e, ?_⟩
    rw [← ClosedSimpleClasses.property_le_iff, LocalChain.ambientAdjoint_property]
    intro X hx
    apply hx _ E.isTensor (E.isTensor.serre ℂ)
    rintro Y ⟨Z, _, simple, ⟨i⟩⟩
    apply E.isTensor.of_iso i.symm
    exact (componentMass_eq_one E (regular_vector C) (regular_ind C) sem n Z
      (ModuleInternalHom.regular Z Z)).mp (one _)
  rintro ⟨e, _⟩
  rw [e]
  linarith

theorem fpIndex_eq_count_iff :
    let := regularLinearModuleCategory (C := C) ℂ
    ∀ [Fintype (Component E sem)],
      E.fpIndex = Fintype.card (Component E sem) ↔ LocalChain.ambientAdjoint C ≤ E := by
  intro reg _
  constructor
  · intro e
    exact ((fpIndex_lt_count_succ_iff E).mp (by rw [e]; linarith)).2
  intro adj
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  have n := (fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))).symm
  have all (o : Component E sem) : componentMass E sem (fusionFPDim ℂ) o = 1 := by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep o
    have hh := componentMass_eq_one E (regular_vector C) (regular_ind C) sem n i.rep
      (ModuleInternalHom.regular i.rep i.rep)
    rw [SimpleClass.of_rep] at hh
    rw [← ClosedSimpleClasses.property_le_iff, LocalChain.ambientAdjoint_property] at adj
    exact hh.mpr (adj _ (fun Q _ _ gen => gen _ ⟨i.rep, trivial, inferInstance, ⟨Iso.refl _⟩⟩))
  rw [fpIndex_eq_component_sum E sem n]
  simp [all]

end CatLib.Frobenius.Local
