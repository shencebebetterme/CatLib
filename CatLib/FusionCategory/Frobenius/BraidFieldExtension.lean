/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:26:17 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.SemilinearBraids
public import CatLib.FusionCategory.Frobenius.CenterSplitting

/-! # Complete reducibility of braids over any algebraically closed field of characteristic zero

A finite index subgroup contains its normal core. Clifford restriction to the core
and finite averaging apply on the complex side of the common form.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open ArtinBraid Representation Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

theorem finite_index {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (ss : ρ.IsSemisimpleRepresentation) (H : Subgroup G) [H.FiniteIndex] :
    IsSemisimpleRepresentation (ρ.comp H.subtype) := by
  let q := (QuotientGroup.mk' H.normalCore).comp H.subtype
  let i := Subgroup.inclusion H.normalCore_le
  have k : q.ker ≤ i.range := by
    intro g hg
    have e : g.val ∈ (QuotientGroup.mk' H.normalCore).ker := hg
    rw [QuotientGroup.ker_mk'] at e
    exact ⟨⟨_,e⟩,rfl⟩
  exact Boundary.finite_semisimple (ρ := ρ.comp H.subtype) q i k
    (Boundary.normal_restriction ρ H.normalCore ss)

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]

theorem simple_braids (proof : External.PureBraids) (X S : C) [Simple S] (n : ℕ)
    (H : Subgroup (GroupOn n)) [H.FiniteIndex] :
    IsSemisimpleRepresentation ((actionOn k X S n).comp H.subtype) := by
  obtain ⟨D,_,_,⟨m⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  let L := m.left
  let R := m.right
  let A := L.F.objPreimage X
  let P := L.F.objPreimage S
  have xp : Simple (L.F.obj P) := Simple.of_iso (L.F.objObjPreimageIso S)
  have sp : Simple P := (simple_iff L P).mpr xp
  let i := SimpleClass.of P
  obtain ⟨e⟩ : Nonempty (P ≅ i.rep) := SimpleClass.of_eq_iff.mp (SimpleClass.of_rep i).symm
  let s : S ≅ L.F.obj i.rep := (L.F.objObjPreimageIso S).symm ≪≫ L.F.mapIso e
  apply (splitting_iff L (L.F.objObjPreimageIso X).symm n i s H.subtype).mp
  apply (splitting_iff R (Iso.refl (R.F.obj A)) n i (Iso.refl _) H.subtype).mpr
  exact finite_index _ (Disk.Slots.all_braids (R.F.obj A) (R.F.obj i.rep)
    (Disk.Slots.braid_iff_pure.mpr (proof D)) n) H

end CatLib.Frobenius.Fields
