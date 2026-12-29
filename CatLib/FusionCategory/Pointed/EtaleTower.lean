/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:50:41 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.EtaleClassification
public import CatLib.FusionCategory.Pointed.EtaleCondensation
public import CatLib.GroupTheory.PreMetricInterval

/-! # Successive pointed condensation and the interval of extensions

For a connected étale algebra `A` in a pointed category, the algebras
containing `A` correspond to the connected étale algebras of its local
module category. On representatives this correspondence is exactly the
existing relative algebra construction `LocalModules.fromExtension`.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory PointedBraiding CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C] {A B : C}
    [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A)
local notation "P" => PreMetricForm.perp (fusionForm k C) (invertibleSupport ha)
local notation "L" => LocalModules A

/-- Frobenius reciprocity on orthogonal labels, with its source the actual
Hom space of local modules. -/
def localLineHomEquiv :
    letI := finiteUnits k C
    ∀ (x : P) (M : L), (ha.localLine x ⟶ M) ≃ₗ[k] (rep x.val ⟶ M.obj.A) := by
  let := finiteUnits k C
  intro x M
  let F := (IsLocalModule A).ι
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := ha.localLine x) (Y := M))
    ⟨F.map_injective,F.map_surjective⟩
  exact e.trans (FusionCenter.adjointHomLinearEquiv k (rightModuleMonad A).adj
    (rep x.val) M.obj).symm

variable (hb : IsConnectedEtaleAlgebraObject k B) (u : A ⟶ B) [IsMonHom u]

/-- Membership in the support after the first condensation is detected
on any representative of the orthogonal coset. -/
theorem mem_support_fromExtension :
    letI := ha.localPointedFusion
    letI := finiteUnits k C
    ∀ x : P, ha.localInduction x ∈
      (LocalModules.fromExtension_connectedEtale k A u hb).invertibleSupport ↔
        x.val ∈ hb.invertibleSupport := by
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k C
  intro x
  let t := LocalModules.fromExtension_connectedEtale k A u hb
  let e : ha.localLine x ≅ rep (ha.localInduction x) := (fromSkeletonToSkeletonIso _).symm
  rw [t.mem_invertibleSupport_of_iso e, hb.mem_invertibleSupport]
  let f := ha.localLineHomEquiv x (LocalModules.fromExtension u).X
  exact ⟨fun ⟨j,hj⟩ => ⟨f j,f.map_ne_zero_iff.mpr hj⟩,
    fun ⟨j,hj⟩ => ⟨f.symm j,f.symm.map_ne_zero_iff.mpr hj⟩⟩

include ha hb in
/-- The class of the relative algebra does not depend on the chosen
embedding into `B`. -/
theorem fromExtension_iso (v : A ⟶ B) [IsMonHom v] :
    Nonempty (Mon.mk (LocalModules.fromExtension u).X ≅ Mon.mk (LocalModules.fromExtension v).X) := by
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k C
  apply ((LocalModules.fromExtension_connectedEtale k A u hb).iso_iff_invertibleSupport_eq
    (LocalModules.fromExtension_connectedEtale k A v hb)).mpr
  ext y
  obtain ⟨x,rfl⟩ := ha.localInduction_surjective y
  rw [ha.mem_support_fromExtension hb u,ha.mem_support_fromExtension hb v]

variable [CharZero k]

/-- Restrict the classification to an upper interval. This uses only the
embedding order, which need not be a lattice. -/
def supportAbove :
    letI := finiteUnits k C
    Set.Ici (of ha) ≃o Set.Ici (supportOrderIso (of ha)) :=
  letI := finiteUnits k C
  let e := supportOrderIso (k := k) (C := C)
  ⟨e.toEquiv.subtypeEquiv (fun a => by
    change of ha ≤ a ↔ e (of ha) ≤ e a
    exact e.le_iff_le.symm),fun {x y} => by
      change e x.val ≤ e y.val ↔ x.val ≤ y.val
      exact e.le_iff_le⟩

/-- Order isomorphism from the interval of algebras containing `A` to
the algebra classes in the local module category. -/
def extensionOrderIso :
    letI := ha.localPointedFusion
    Set.Ici (of ha) ≃o CondensableAlgebraClass k L := by
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k C
  let := finiteUnits k L
  let h := ha.invertibleSupport_isIsotropic
  let e := h.reduction.isotropicCongr (fusionForm k L)
    ha.localReductionEquiv ha.localReductionEquiv_q
  exact ((ha.supportAbove.trans h.intervalOrderIso).trans e).trans supportOrderIso.symm

/-- The relative algebra realizes this order isomorphism for every
embedding of algebra objects, with no compatible choices of cochains. -/
theorem extensionOrderIso_of :
    letI := ha.localPointedFusion
    ha.extensionOrderIso ⟨of hb, (of_le_of_iff ha hb).mpr ⟨u,inferInstance⟩⟩ =
      of (LocalModules.fromExtension_connectedEtale k A u hb) := by
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k C
  let := finiteUnits k L
  let h := ha.invertibleSupport_isIsotropic
  let b : Set.Ici (of ha) := ⟨of hb, (of_le_of_iff ha hb).mpr ⟨u,inferInstance⟩⟩
  let e := h.reduction.isotropicCongr (fusionForm k L)
    ha.localReductionEquiv ha.localReductionEquiv_q
  let t := LocalModules.fromExtension_connectedEtale k A u hb
  change supportOrderIso.symm (e (h.intervalOrderIso (ha.supportAbove b))) = of t
  apply supportOrderIso.injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  ext y
  obtain ⟨x,rfl⟩ := ha.localInduction_surjective y
  change ha.localReductionEquiv (QuotientGroup.mk x) ∈
    (h.pushforward (ha.supportAbove b)).val.map ha.localReductionEquiv.toMonoidHom ↔
      ha.localInduction x ∈ t.invertibleSupport
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, h.mem_pushforward,
    ha.mem_support_fromExtension hb u]
  rfl

end CatLib.IsConnectedEtaleAlgebraObject
