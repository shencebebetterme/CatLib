/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:55:13 +08:00
-/
module

public import CatLib.QuantumTopology.GlobalDimension
public import CatLib.QuantumTopology.Prefusion
public import CatLib.TwoCategory.Structural.Dimension.Presemisimple
import Canon.Lemmas.Bicategory.Presemisimple.HomDimUniform
import Canon.Lemmas.Bicategory.Semistrict.Dimension

/-! # Comparing the vertex normalizations in the four-dimensional state sum

The two notions of simple object give the same components. On a loop category
we may compute the bicategorical squared norm using its monoidal duality.
This identifies each component weight before taking the sum of reciprocals.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

namespace FinitePresemisimple
variable [FinitePresemisimple k B]

theorem toBicategory :
    letI := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
    Bicategory.IsFinitePresemisimple k B := by
  let := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
  refine ⟨presemisimple k, ?_, finite_simple k⟩
  intro X Y
  have h := LocallyFiniteSemisimple.homSemisimple k X Y
  exact Linear.IsFiniteSemisimple.mk_of_finite_simpleClasses h.toIsSemisimpleCategory
    (fun f g => h.finiteDimensional_hom f g) h.finite_simpleClasses

/-- The two quotients of the simple objects by the relation of admitting
a nonzero arrow agree, without any choice of representatives. -/
def componentsEquiv : SimpleComponents B ≃ Components k B where
  toFun := Quot.lift (fun X => Quotient.mk (componentSetoid k B)
    ⟨X.1, (isSimple_iff k X.1).mp X.2⟩) (fun _ _ h => Quotient.sound h)
  invFun := Quotient.lift (fun X => Quot.mk SameComponent
    ⟨X.1, (isSimple_iff k X.1).mpr X.2⟩) (fun _ _ h => Quot.sound h)
  left_inv q := Quot.inductionOn q (fun _ => rfl)
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

variable [IsAlgClosed k]

theorem loopSquaredNorm (X : B) [SimpleObject X] (f : X ⟶ X) [Simple f] :
    letI := endFusion k X
    letI := endRigid X
    letI := QuantumTopology.isFusion k (X ⟶ X)
    Bicategory.squaredNorm k f = TensorCat.squaredNorm k f := by
  let := endFusion k X
  let := endRigid X
  let := QuantumTopology.isFusion k (X ⟶ X)
  let := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
  let := toBicategory k (B := B)
  have h (u : 𝟙 X ⟶ 𝟙 X) : Bicategory.endScalar k u = TensorCat.endScalar k u := by
    obtain ⟨t, rfl⟩ := Bicategory.IsFinitePresemisimple.exists_eq_smul_id (k := k) (𝟙 X) u
    rw [Bicategory.endScalar_smul_id k (id_nonzero _), TensorCat.endScalar_smul_id k (id_nonzero _)]
  obtain ⟨e⟩ := TensorCat.nonempty_iso_rightDual_rightDual k f
  rw [Bicategory.squaredNorm_eq_squaredNormWith k
    (LocallyLinear.whiskerLeft_smul (k := k)) (LocallyLinear.smul_whiskerRight (k := k))
    (adjunctionOfPairing f (fᘁ : X ⟶ X)) (adjunctionOfPairing (fᘁ : X ⟶ X)
      ((fᘁ : X ⟶ X)ᘁ : X ⟶ X)) e
    (Bicategory.IsFinitePresemisimple.exists_eq_smul_id (k := k) f),
    TensorCat.squaredNorm_eq_squaredNormOf k f e, Bicategory.squaredNormWith, h, h]
  rfl

theorem homDim_self (X : B) [SimpleObject X] : Bicategory.homDim k X X = loopDim k X := by
  let := endFusion k X
  let := endRigid X
  let := QuantumTopology.isFusion k (X ⟶ X)
  unfold loopDim
  rw [← QuantumTopology.globalDim, TensorCat.globalDim_eq_finsum, Bicategory.homDim,
    ← finsum_comp_equiv ((QuantumTopology.quotientLabels (X ⟶ X)).trans
      (QuantumTopology.labels (X ⟶ X)))]
  refine finsum_congr fun q => ?_
  have := q.2
  exact (loopSquaredNorm k X q.1.out).trans (TensorCat.squaredNorm_eq_of_iso k
    (QuantumTopology.labelIso (X ⟶ X) (SimpleClass.of q.1.out) ≪≫
      SimpleClass.repOfIso q.1.out)).symm

variable [CharZero k]

theorem componentDim_eq (c : SimpleComponents B) :
    Bicategory.componentDim k c = TwoCategory.componentDim k (componentsEquiv k c) := by
  let := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
  let := toBicategory k (B := B)
  induction c using Quot.inductionOn with
  | _ X =>
    have := (isSimple_iff k X.1).mp X.2
    exact (Bicategory.IsFinitePresemisimple.componentDim_mk (k := k) X).trans (homDim_self k X.1)

theorem dimension_eq (B : Type*) [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [FinitePresemisimple k B] :
    Bicategory.dim B k = dimension k B := by
  let := Fintype.ofFinite (Components k B)
  let := Fintype.ofEquiv _ (componentsEquiv k (B := B)).symm
  rw [Bicategory.dim, finsum_eq_sum_of_fintype, dimension_eq_sum_equiv k B (componentsEquiv k)]
  exact Finset.sum_congr rfl fun c _ => congrArg Inv.inv (componentDim_eq k c)

end FinitePresemisimple
end CatLib.TwoCategory
