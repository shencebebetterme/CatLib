/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:04:03 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.HilbertExtension
public import CatLib.FusionCategory.SuperWitt.Representatives
public import CatLib.FusionCategory.Fermionic.OddLine
public import CatLib.FusionCategory.Unitarity.DeligneHilbert
public import CatLib.FusionCategory.Witt.UnitaryGenerators

/-! # The unitarizable subgroup of the super-Witt group

Unitarizability of a Witt class is equivalent to that of its image under
base change. The image subgroup on the super-Witt side is characterized
by the existence of a slightly degenerate representative with a Hilbert
presentation. The full Ising kernel survives the restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- A unitary presentation of super vector spaces. -/
theorem SVec.unitaryModel : Nonempty (UnitaryModel (SVec ℂ)) := by
  let := PointedFusionCategory.ofExisting ℂ (SVec ℂ)
    (Fermionic.oddLine.pointed (fun X _ => simple_iso_unit_or_odd ℂ X))
  exact PointedFusionCategory.unitaryModel (SVec ℂ)

/-- Extension by super vector spaces preserves and reflects unitarizability. -/
theorem Witt.Model.tensorSVec_unitaryModel_iff (X : Witt.Model ℂ) :
    Nonempty (UnitaryModel X.tensorSVec.C) ↔ Nonempty (UnitaryModel X.C) :=
  (UnitaryModel.deligneProduct_iff (C := X.C) (D := SVec ℂ)).trans
    ⟨And.left, fun h => ⟨h,SVec.unitaryModel⟩⟩

namespace SuperWitt

/-- The image of unitarizable Witt classes under scalar extension. -/
def unitarizableSubgroup : AddSubgroup (SuperWittGroup ℂ) :=
  Witt.unitarizableSubgroup.map (baseChange ℂ)

theorem comap_unitarizableSubgroup :
    unitarizableSubgroup.comap (baseChange ℂ) = Witt.unitarizableSubgroup := by
  apply AddSubgroup.comap_map_eq_self
  rw [Fermionic.kernel_eq_isingSubgroup]
  exact Witt.isingSubgroup_le_unitarizable

theorem baseChange_mem_unitarizable_iff {x : WittGroup ℂ} :
    baseChange ℂ x ∈ unitarizableSubgroup ↔ x ∈ Witt.unitarizableSubgroup :=
  SetLike.ext_iff.mp comap_unitarizableSubgroup x

/-- A super-Witt class has a unitarizable representative exactly when it
has a unitarizable lift. -/
theorem mem_unitarizableSubgroup_iff {x : SuperWittGroup ℂ} :
    x ∈ unitarizableSubgroup ↔
      ∃ B : Model ℂ, classOf B = x ∧ Nonempty (UnitaryModel B.C) :=
  mem_map_iff_representative Witt.unitarizableSubgroup
    (fun X => Nonempty (UnitaryModel X.C)) (fun B => Nonempty (UnitaryModel B.C))
    (fun _ => Witt.mem_unitarizableSubgroup_iff)
    (fun X => X.tensorSVec_unitaryModel_iff.mpr) (fun _ _ h => h.unitaryModel_iff.mpr)

/-- The homomorphism between the two unitarizable subgroups. -/
def unitaryBaseChange : Witt.unitarizableSubgroup →+ unitarizableSubgroup :=
  ((baseChange ℂ).domRestrict Witt.unitarizableSubgroup).codRestrict
    unitarizableSubgroup fun x => baseChange_mem_unitarizable_iff.mpr x.property

theorem unitaryBaseChange_surjective : Function.Surjective unitaryBaseChange := by
  rintro ⟨_,a,h,rfl⟩
  exact ⟨⟨a,h⟩,rfl⟩

theorem unitaryBaseChange_ker :
    unitaryBaseChange.ker = (Witt.isingSubgroup ℂ).addSubgroupOf Witt.unitarizableSubgroup := by
  rw [unitaryBaseChange, AddMonoidHom.ker_codRestrict,
    AddMonoidHom.ker_domRestrict, Fermionic.kernel_eq_isingSubgroup]

/-- Killing Ising identifies the unitarizable Witt and super-Witt groups. -/
def unitaryQuotientEquiv :
    Witt.unitarizableSubgroup ⧸ (Witt.isingSubgroup ℂ).addSubgroupOf
        Witt.unitarizableSubgroup ≃+ unitarizableSubgroup :=
  (QuotientAddGroup.quotientAddEquivOfEq unitaryBaseChange_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ unitaryBaseChange_surjective)

@[simp] theorem unitaryQuotientEquiv_mk (x : Witt.unitarizableSubgroup) :
    unitaryQuotientEquiv x = unitaryBaseChange x := rfl

end SuperWitt
end CatLib
