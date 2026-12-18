/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:36:37 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenData

/-! # Identification of the prime factors in the ambient category -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix AddChar
open scoped MatrixGroups
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
local notation "ρ₀" => ProjGenLinGroup.mk
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ



attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

local instance subBraided (A : Sub) : BraidedFusionCategory ℂ A.Category :=
  BraidedFusionCategory.ofExisting ℂ A.Category

local instance subLabels (A : Sub) : Fintype (SimpleClass A.Category) :=
  SimpleClass.fintype ℂ A.Category

def factorLevel (r : RibbonStructure C) (A : Sub) := ribbonTwistLevel (A.restrictRibbon r)

def Modeled (r : RibbonStructure C) (A : Sub) : Prop :=
  (A.restrictRibbon r).IsModular ℂ ∧ Nonempty (EvenData (A.restrictRibbon r))

variable (r)
theorem factor_twist (A : Sub) (i : SimpleClass A.Category) :
    t (A.simpleEquiv i).1 = twistScalar ℂ (A.restrictRibbon r) i := by
  let F := A.property.ι
  let f := (A.underlyingRepIso i).hom
  have ne : f ≠ 0 := fun z => id_nonzero _ (by
    have e := (A.underlyingRepIso i).hom_inv_id
    change f ≫ _ = _ at e
    rw [z,Limits.zero_comp] at e
    exact e.symm)
  have e := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app (F.obj i.rep) = r.θ.hom.app (A.simpleEquiv i).1.rep ≫ f at e
  have eq : F.map ((A.restrictRibbon r).θ.hom.app i.rep) = r.θ.hom.app (F.obj i.rep) := rfl
  erw [← eq,← twistScalar_smul_id ℂ r,← twistScalar_smul_id ℂ (A.restrictRibbon r),F.map_smul,
    F.map_id,Linear.smul_comp,Linear.comp_smul,Category.comp_id,Category.id_comp] at e
  exact smul_left_injective ℂ ne e.symm

theorem factor_dvd (A : Sub) : factorLevel r A ∣ N := by
  apply (ribbonTwistLevel_dvd_iff (A.restrictRibbon r) N).mpr
  intro i
  rw [← factor_twist]
  exact (ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _) _

variable {r}
namespace Action
variable (h : Action r)
include h

theorem factor_prime {A : Sub} (p : Prime A) :
    Prime (⊤ : ClosedSimpleClasses ℂ A.Category) := by
  let g (i : SimpleClass A.Category) := (A.simpleEquiv i).val
  have inj : Function.Injective g := Subtype.val_injective.comp A.simpleEquiv.injective
  have un : g (fusionUnitClass ℂ) = u := A.unit_label
  constructor
  · intro e
    apply p.1
    apply le_antisymm _ (trivial_le _)
    intro i hi
    obtain ⟨j,hj⟩ := A.simpleEquiv.surjective ⟨i,hi⟩
    have a : j ∈ (⊤ : ClosedSimpleClasses ℂ A.Category) := trivial
    rw [e] at a
    change j = fusionUnitClass ℂ at a
    exact (congrArg Subtype.val hj).symm.trans ((congrArg g a).trans un)
  intro B _
  let P : Sub := {
    mem := fun j => ∃ i ∈ B, g i = j
    unit := ⟨_,B.unit,un⟩
    dual := fun j hj => by rw [h.self_dual];exact hj
    mul := by
      rintro _ _ l ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ nz
      have al := A.mul _ _ _ (A.simpleEquiv i).2 (A.simpleEquiv j).2 nz
      obtain ⟨k,hk⟩ := A.simpleEquiv.surjective ⟨l,al⟩
      have e : g k = l := congrArg Subtype.val hk
      exact ⟨k,B.mul i j k hi hj (by
        rw [A.multiplicity]
        change fusionMultiplicity ℂ (g i).rep (g j).rep (g k).rep ≠ 0
        rwa [e]),e⟩ }
  have le : P ≤ A := by rintro _ ⟨i,_,rfl⟩; exact (A.simpleEquiv i).2
  rcases p.2 P le with eq|eq
  · left
    apply le_antisymm _ (trivial_le _)
    intro i hi
    have a : g i ∈ P := ⟨i,hi,rfl⟩
    rw [eq] at a
    exact inj ((show g i = u from a).trans un.symm)
  right
  apply top_unique
  intro i _
  have a : g i ∈ P := by rw [eq];exact (A.simpleEquiv i).2
  obtain ⟨j,hj,e⟩ := a
  exact inj e ▸ hj

theorem factor_model {A : Sub} (p : Prime A) : Modeled r A :=
  ⟨(h.subcategory A).modular,(h.subcategory A).even_data (h.factor_prime p)⟩

end Action

end CatLib.Transitive
