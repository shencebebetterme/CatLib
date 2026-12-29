/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:55:44 +08:00
-/
module

public import CatLib.Modular.DataLift
public import CatLib.Modular.PointedRealization
public import CatLib.FusionCategory.Pointed.RibbonIsometry
import CatLib.FusionCategory.Pointed.Braided.Transport.Properties
import CatLib.TensorCategory.GroupRingCategorification

/-! # Pointed modular data determine the ribbon category

Recover the group on the original labels from the integral row ring.
Every realization has this very group of simples, with self-braiding
equal to the product of the dimension sign and inverse diagonal.
Lifting the identity isometry therefore keeps all the labels.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

namespace ModularDatum.Categorification
variable {I : Type*} [Fintype I] [DecidableEq I] {D : ModularDatum ℂ I}
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (Q : D.Categorification C) (hp : D.based.IsPointed)

theorem pointedGroup :
    letI := hp.labelCommGroup D.vacuum_basis
    TensorCategory.IsGroupOfSimples (fun i => (Q.indices i).rep) := by
  let := hp.labelCommGroup D.vacuum_basis
  refine ⟨fun _ => inferInstance,?_,?_,
    Q.pointed_iff_dim_sq.mpr (D.pointed_iff_dim_sq.mp hp),inferInstance⟩
  · intro X hX
    refine ⟨Q.indices.symm (SimpleClass.of X),?_,?_⟩
    · dsimp only
      rw [Q.indices.apply_symm_apply]
      exact ⟨(SimpleClass.repOfIso X).symm⟩
    · intro a ha
      apply Q.indices.injective
      rw [Q.indices.apply_symm_apply]
      exact SimpleClass.eq_of_iso (ha.some.symm ≪≫ (SimpleClass.repOfIso X).symm)
  · intro i j
    apply GrothendieckRing.iso_of_eq_simple ℂ
    rw [GrothendieckRing.of_tensor,← Q.on_basis,← Q.on_basis,← Q.on_basis,← map_mul]
    exact congrArg Q.ringEquiv (hp.basis_product i j).symm

theorem self_braiding :
    letI := hp.labelCommGroup D.vacuum_basis
    ∀ i, (β_ (Q.indices i).rep (Q.indices i).rep).hom =
      (D.pointedQuadratic hp.basis_product i : ℂ) • 𝟙 _ := by
  let := hp.labelCommGroup D.vacuum_basis
  let := Fintype.ofEquiv I Q.indices
  have hg := Q.pointedGroup hp
  let := AdmitsFusion.ofExisting ℂ C
  obtain ⟨q,hq⟩ := hg.exists_units_braiding_self (k := ℂ)
  intro i
  have h := PointedBraiding.twist_of_self ℂ hg Q.ribbon
    (q := q) (fun g => hq g _ ⟨Iso.refl _⟩) i
  have hd : (PointedBraiding.dimensionSign ℂ hg Q.ribbon i : ℂ) = D.S D.vacuum i := by
    rw [← Q.sMatrix_eq,ModularDimension.vacuum_label Q,sMatrix_vacuum_over]
    rfl
  rw [hd] at h
  have eq : D.dimensionSign hp.basis_product i * q i = (D.T i)⁻¹ :=
    Units.ext (smul_left_injective ℂ (id_nonzero (Q.indices i).rep)
      (h.symm.trans (Q.twist_eq i)))
  have val : D.pointedQuadratic hp.basis_product i = q i := by
    rw [pointedQuadratic,← eq,← mul_assoc,← pow_two,D.dimensionSign_sq,one_mul]
  rw [val]
  exact hq i _ ⟨Iso.refl _⟩

end ModularDatum.Categorification

namespace ModularDataEquiv
variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}
    (e : ModularDataEquiv ℂ r s)

/-- In every rank, pointed modular data lift with the given labels,
including the signs of arbitrary ribbon structures. -/
theorem lifts_of_pointed (hm : r.IsModular ℂ) (pt : IsPointedTensorCategory (C := C)) :
    e.Lifts := by
  classical
  let := SimpleClass.fintype ℂ C
  let A := modularDatumOfRibbon ℂ r hm
  let Q := categorificationOfRibbon ℂ r hm
  let R := A.categorificationOfMatrices s e.labels e.unit (fun i j => (e.entry i j).symm)
    (fun i => (e.twist i).symm.trans (Q.twistScalar_eq i))
  have hp : A.based.IsPointed := A.pointed_iff_dim_sq.mpr (Q.pointed_iff_dim_sq.mp pt)
  let := hp.labelCommGroup A.vacuum_basis
  let q := A.pointedQuadratic hp.basis_product
  obtain ⟨E,h⟩ := (PointedBraiding.exists_equivalence_on_simples_iff
    (q := q) (r := q) (Q.pointedGroup hp) (R.pointedGroup hp)
    (Q.self_braiding hp) (R.self_braiding hp) (MulEquiv.refl _)).mpr (fun _ => rfl)
  exact e.lifts_of_iso E h

end ModularDataEquiv
end CatLib
