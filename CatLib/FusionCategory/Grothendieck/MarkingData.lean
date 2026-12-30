/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:27:05 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedStabilizer
public import CatLib.FusionCategory.Grothendieck.ModularMarking
public import CatLib.Modular.RibbonAction

/-! # Markings and permutations of modular data

A change of labels prescribed by a bijection of modular data comes from
a ribbon equivalence exactly when that bijection lifts. In characteristic
zero, invertibility of S recovers the fusion coefficients, so the data
automorphism group embeds in the table automorphism group.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
attribute [local instance] BraidedFusionCategory.ofExisting

namespace RibbonRealization
variable (P : RibbonRealization.{u,v,w} k h)

section
variable (Q : RibbonRealization.{u',v',w} k h) (e : ModularDataEquiv k P.ribbon Q.ribbon)

/-- Test lifting at an already specified permutation, even for degenerate S. -/
theorem carries_iff_lifts (σ : t.automorphisms)
    (l : ∀ i, e.labels (P.labels i) = Q.labels (σ.val i)) :
    P.Carries Q σ ↔ e.Lifts := by
  rw [P.carries_iff_labels]
  constructor
  · rintro ⟨E,t,m⟩
    refine ⟨E,t,Equiv.ext fun i => ?_⟩
    obtain ⟨j,rfl⟩ := P.labels.surjective i
    exact (m j).trans (l j).symm
  · rintro ⟨E,t,m⟩
    refine ⟨E,t,fun i => ?_⟩
    rw [m]
    exact l i

variable [CharZero k] (m : P.ribbon.IsModular k)

/-- Transport simple classes to the numbering of the fusion table using
Verlinde's formula on the source. -/
def dataPermutation : t.automorphisms :=
  ⟨(P.labels.trans e.labels).trans Q.labels.symm,
    change_labels_mem ((e.table m P.labels).trans P.table_eq) Q.table_eq⟩

theorem dataPermutation_labels (i : Fin n) :
    Q.labels ((P.dataPermutation Q e m).val i) = e.labels (P.labels i) :=
  Q.labels.apply_symm_apply _

theorem dataPermutation_lifts :
    P.Carries Q (P.dataPermutation Q e m) ↔ e.Lifts :=
  P.carries_iff_lifts Q e _ (fun i => (P.dataPermutation_labels Q e m i).symm)

end

variable [CharZero k] (m : P.ribbon.IsModular k)

/-- The embedding of automorphisms of the modular data in the permutation
group of the fusion table. -/
def dataLabelHom : ModularDataEquiv k P.ribbon P.ribbon →* t.automorphisms where
  toFun e := P.dataPermutation P e m
  map_one' := Subtype.ext (Equiv.ext fun i => P.labels.symm_apply_apply i)
  map_mul' e f := by
    refine Subtype.ext (Equiv.ext fun i => P.labels.injective ?_)
    change P.labels ((P.dataPermutation P (e * f) m).val i) =
      P.labels ((P.dataPermutation P e m).val ((P.dataPermutation P f m).val i))
    rw [dataPermutation_labels,dataPermutation_labels,dataPermutation_labels]
    rfl

theorem dataLabelHom_injective : Function.Injective (P.dataLabelHom m) := by
  intro e f eq
  apply ModularDataEquiv.ext
  ext i
  obtain ⟨j,rfl⟩ := P.labels.surjective i
  exact (P.dataPermutation_labels P e m j).symm.trans
    ((congrArg (fun σ : t.automorphisms => P.labels (σ.val j)) eq).trans
      (P.dataPermutation_labels P f m j))

/-- The marked stabilizer detects precisely which data symmetries lift. -/
theorem dataLabelHom_mem_stabilizer_iff (e : ModularDataEquiv k P.ribbon P.ribbon) :
    P.dataLabelHom m e ∈ MulAction.stabilizer t.automorphisms
      (Quotient.mk (modularMarkings k h).marked ⟨P,m⟩) ↔ e.Lifts :=
  (modular_smul_mk_iff k h ⟨P,m⟩ ⟨P,m⟩ _).trans (P.dataPermutation_lifts P e m)

/-- The homomorphism on simple labels factors through the actual action on
the modular data. -/
theorem dataLabelHom_comp_autoToData :
    (P.dataLabelHom m).comp (P.ribbon.autoToData k) = P.labelHom := by
  apply MonoidHom.ext
  intro a
  refine Subtype.ext (Equiv.ext fun i => P.labels.injective ?_)
  change P.labels ((P.dataPermutation P (P.ribbon.autoToData k a) m).val i) =
    P.labels ((P.labelHom a).val i)
  rw [dataPermutation_labels,RibbonStructure.autoToData_labels]
  obtain ⟨x,w⟩ := a
  revert w
  refine Quotient.inductionOn x ?_
  intro E _
  exact (P.toRealization.labelPermutation_apply P.toRealization E.equiv i).symm

/-- Inside the table automorphism group, ribbon symmetries are precisely
the intersection of the liftable braided symmetries with the symmetries
of the modular data. -/
theorem labelHom_range_eq_inf_data :
    P.labelHom.range = P.toBraidedRealization.labelHom.range ⊓ (P.dataLabelHom m).range := by
  refine le_antisymm (le_inf P.labelHom_range_le ?_) ?_
  · rintro _ ⟨a,rfl⟩
    exact ⟨P.ribbon.autoToData k a,DFunLike.congr_fun (P.dataLabelHom_comp_autoToData m) a⟩
  · rintro _ ⟨b,e,rfl⟩
    change P.dataLabelHom m e ∈ P.toBraidedRealization.labelHom.range at b
    rw [BraidedRealization.labelHom_range,MulAction.mem_stabilizer_iff,
      BraidedRealization.smul_mk_eq_iff_carries] at b
    rw [P.labelHom_range,MulAction.mem_stabilizer_iff,smul_mk_eq_iff_carries]
    refine ⟨b,fun i => ?_⟩
    exact (e.twist (P.labels i)).trans (congrArg (FusionCenter.twistScalar k P.ribbon)
      (P.dataPermutation_labels P e m i).symm)

theorem modular_stabilizer_eq_image :
    MulAction.stabilizer t.automorphisms
      (Quotient.mk (modularMarkings k h).marked ⟨P,m⟩) =
    (P.ribbon.autoToData k).range.map (P.dataLabelHom m) := by
  rw [← MonoidHom.range_comp,dataLabelHom_comp_autoToData,P.labelHom_range]
  ext σ
  exact (modular_smul_mk_iff k h ⟨P,m⟩ ⟨P,m⟩ σ).trans
    (smul_mk_eq_iff_carries k h P P σ).symm

end RibbonRealization
end CatLib.FusionTable
