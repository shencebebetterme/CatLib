/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:39:50 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.EtaleTower
public import CatLib.GroupTheory.PreMetricTower
public import CatLib.FusionCategory.FlattenExtension

/-! # Condensation in stages for braided pointed fusion categories

Given an algebra map from A to B, condensing B is linearly braided
equivalent to condensing A and then the relative algebra of B. The
comparison matches the free local lines at all three stages.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject

open CategoryTheory MonoidalCategory PointedBraiding CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C] {A B : C}
    [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    (u : A ⟶ B) [IsMonHom u]
local notation "Q" => fusionForm k C
local notation "L" => LocalModules A

/-- On each simple with label orthogonal to B the canonical flattening
sends successive induction along A and the relative algebra to induction
along B. No nondegeneracy or characteristic-zero hypothesis is needed. -/
theorem condensation_in_stages :
    letI := finiteUnits k C
    letI := ha.localPointedFusion
    letI := ha.localPointedFusion.rigid
    letI := finiteUnits k L
    let hd := LocalModules.fromExtension_connectedEtale k A u hb
    let E := LocalModules.flattenExtension ha u
    ∀ x : (Q).perp hb.invertibleSupport,
        ∃ y : (fusionForm k L).perp hd.invertibleSupport,
          (∃ z : (Q).perp ha.invertibleSupport, z.val = x.val ∧ y.val = ha.localInduction z) ∧
          Nonempty (E.equiv.functor.obj (hd.localLine y) ≅ hb.localLine x) := by
  let := finiteUnits k C
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k L
  let hd := LocalModules.fromExtension_connectedEtale k A u hb
  have le := ha.invertibleSupport_mono hb ((of_le_of_iff ha hb).mpr ⟨u,inferInstance⟩)
  have perp := hb.invertibleSupport_isIsotropic.mem_perp_via le
    ha.localInduction ha.localInduction_surjective
    (fun x => ha.localReductionEquiv_q (QuotientGroup.mk x))
    (ha.mem_support_fromExtension hb u)
  let := hd.localPointedFusion
  let := hd.localPointedFusion.rigid
  let := hb.localPointedFusion
  let := hb.localPointedFusion.rigid
  let E := LocalModules.flattenExtension ha u
  refine fun x => ?_
  let z : (Q).perp ha.invertibleSupport := ⟨x.val,(Q).perp_antitone le x.property⟩
  let y : (fusionForm k L).perp hd.invertibleSupport :=
    ⟨ha.localInduction z,(perp z).mpr x.property⟩
  refine ⟨y,⟨z,rfl,rfl⟩,?_⟩
  let M := hd.localLine y
  let V := hb.localLine x
  let N := E.equiv.functor.obj M
  let : Simple (𝟙_ (LocalModules (LocalModules.fromExtension u).X)) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ (LocalModules B)) := FusionCategory.simpleUnit k
  let : Simple M := ((isTensorInvertible_iff_isUnit M).mpr (hd.localInduction y).isUnit).simple
  let : Simple V := ((isTensorInvertible_iff_isUnit V).mpr (hb.localInduction x).isUnit).simple
  let : Simple N := simple_obj E.equiv.functor M
  let i : ha.localLine z ≅ rep y.val := (fromSkeletonToSkeletonIso _).symm
  let a : (V ⟶ N) ≃ₗ[k] (rep z.val ⟶ M.obj.A.obj.A) := hb.localLineHomEquiv x N
  let b : (M ⟶ M) ≃ₗ[k] (ha.localLine z ⟶ M.obj.A) :=
    (hd.localLineHomEquiv y M).trans (Linear.homCongr k i.symm (Iso.refl _))
  let e := (b.trans (ha.localLineHomEquiv z M.obj.A)).trans a.symm
  have nz : e (𝟙 M) ≠ 0 := e.map_ne_zero_iff.mpr (id_nonzero M)
  let := isIso_of_hom_simple nz
  exact ⟨(asIso (e (𝟙 M))).symm⟩

end CatLib.IsConnectedEtaleAlgebraObject
