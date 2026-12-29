/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:23:06 +08:00
-/
module

public import CatLib.Modular.VacuumSquare
public import CatLib.Modular.RibbonTranslation
public import CatLib.Modular.MugerCriterion
public import CatLib.Modular.RibbonEquiv
public import CatLib.FusionCategory.Finiteness.BraidedClasses

/-! # Unmarked data and translation of the vacuum

An arbitrary matching of S and T becomes unit preserving after a
canonical correction. The image of the unit determines the object
by which we translate. No rank bound enters this reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace TensorCategory.HaveSameModularData
variable {k : Type*} [Field k] [IsAlgClosed k]
  {C D B : Type*} [Category* C] [Category* D] [Category* B]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B]
  {θ : 𝟭 C ≅ 𝟭 C} {η : 𝟭 D ≅ 𝟭 D} {ζ : 𝟭 B ≅ 𝟭 B}

/-- Inverting the matching exchanges the two sets of unmarked data. -/
theorem symm
    (h : HaveSameModularData k θ η) :
    HaveSameModularData k η θ := by
  obtain ⟨p,q,e,a,t⟩ := h
  refine ⟨q,p,e.symm,fun i j => ?_,fun i => ?_⟩
  · rw [← a,e.apply_symm_apply,e.apply_symm_apply]
  · rw [← t,e.apply_symm_apply]

/-- Compose two joint matchings of unmarked S and T. -/
theorem trans (h : HaveSameModularData k θ η) (g : HaveSameModularData k η ζ) :
    HaveSameModularData k θ ζ := by
  obtain ⟨p,_,e,a,t⟩ := h
  obtain ⟨_,q,f,b,z⟩ := g
  exact ⟨p,q,e.trans f,fun i j => (b _ _).trans (a i j),fun i => (z _).trans (t i)⟩

end TensorCategory.HaveSameModularData

variable {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
  {r : RibbonStructure C} {s : RibbonStructure D}

local notation "u" => fusionUnitClass (C := C) ℂ

theorem SMatrixEquiv.positive (e : SMatrixEquiv ℂ r s) (h : PositiveRibbon r) :
    PositiveRibbon s := by
  apply (positiveRibbon_iff s).mpr
  intro j
  obtain ⟨i,rfl⟩ := e.labels.surjective j
  obtain ⟨a,ha,b⟩ := (positiveRibbon_iff r).mp h i
  exact ⟨a,ha,(e.dimension i).symm.trans b⟩

/-- Restore the vacuum by translating the target labels and modifying
its ribbon by monodromy with the image of the vacuum. -/
def ModularDataEquiv.correctVacuum (e : SimpleClass C ≃ SimpleClass D)
    (a : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j))
    (t : ∀ i, twistScalar ℂ r i = twistScalar ℂ s (e i))
    (hx : Nonempty ((e u).rep ⊗ (e u).rep ≅ 𝟙_ D)) :
    ModularDataEquiv ℂ r (s.translate (e u) hx) := by
  let P := tensorSimplePerm (e u).rep hx.some
  have ht : twistScalar ℂ s (e u) = 1 := (t u).symm.trans (twistScalar_vacuum_over ℂ r)
  refine ⟨⟨e.trans P.symm,P.symm_apply_eq.mpr
    (RibbonStructure.tensorSimplePerm_unit (e u) hx).symm,?_⟩,?_⟩
  · intro i j
    rw [a,s.translate_entry (e u) hx ht]
    exact congrArg₂ (s.sMatrix ℂ) (P.apply_symm_apply _).symm (P.apply_symm_apply _).symm
  · intro i
    rw [t,s.translate_twist (e u) hx ht]
    exact congrArg (twistScalar ℂ s) (P.apply_symm_apply _).symm

/-- Two unmarked modular data coincide exactly when some translation
of the target has the same marked data. -/
theorem haveSameModularData_iff_translate (hr : r.IsModular ℂ) (hs : s.IsModular ℂ) :
    TensorCategory.HaveSameModularData ℂ r.θ s.θ ↔
      ∃ (x : SimpleClass D) (hx : Nonempty (x.rep ⊗ x.rep ≅ 𝟙_ D)),
        twistScalar ℂ s x = 1 ∧ Nonempty (ModularDataEquiv ℂ r (s.translate x hx)) := by
  constructor
  · rintro ⟨_,_,e,a,t⟩
    have A : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j) := fun i j => (a i j).symm
    have T : ∀ i, twistScalar ℂ r i = twistScalar ℂ s (e i) := fun i => (t i).symm
    have h := SMatrixEquiv.vacuum_square hr hs e A
    exact ⟨e u,h,(T u).symm.trans (twistScalar_vacuum_over ℂ r),
      ⟨ModularDataEquiv.correctVacuum e A T h⟩⟩
  · rintro ⟨x,hx,ht,⟨e⟩⟩
    exact e.haveSameModularData.trans (s.translate_data x hx ht)

/-- A positive ribbon and any nontrivial allowed translation give
inequivalent ribbons with matching unmarked data. -/
theorem RibbonStructure.translate_obstruction (hr : r.IsModular ℂ) (hp : PositiveRibbon r)
    (x : SimpleClass C) (hx : Nonempty (x.rep ⊗ x.rep ≅ 𝟙_ C))
    (ht : twistScalar ℂ r x = 1) (ne : x ≠ u) :
    let q := r.translate x hx
    q.IsModular ℂ ∧ ¬ PositiveRibbon q ∧
      TensorCategory.HaveSameModularData ℂ r.θ q.θ ∧
      ¬ TensorCategory.IsRibbonEquivalent ℂ r.θ q.θ := by
  intro q
  let P := tensorSimplePerm x.rep hx.some
  have hm : q.IsModular ℂ := q.isModular_iff_isMugerNondegenerate.mpr
    (r.isModular_iff_isMugerNondegenerate.mp hr)
  have hn : ¬ PositiveRibbon q := fun h => ne
    ((RibbonStructure.tensorSimplePerm_unit x hx).symm.trans
      (SMatrixEquiv.unit_of_positive h hp hr P (r.translate_entry x hx ht)))
  refine ⟨hm,hn,(r.translate_data x hx ht).symm,?_⟩
  intro h
  obtain ⟨E,t⟩ := (RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ r q).mpr h
  exact hn ((ModularDataEquiv.ofPreservesTwist ℂ r q E t).positive hp)

end CatLib
