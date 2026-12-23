/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:33:43 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BurnsideTransfer
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.TensorCategory.Module.EtaleDescent

/-! # Scalar extension of nondegenerate braided fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.Witt.ChangeField
open CategoryTheory MonoidalCategory DeligneTensorProduct ScalarExtension
open scoped Classical ScalarExtension TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type} (L : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] [CharZero L] [Algebra K L]

variable (X : Model K)
local notation "D" => ScalarExtension K L X.C
local notation "J" => ScalarExtension.of K L X.C

def family : SchurGenerators K (simpleLabels.{0} X.C) X.C :=
  SchurGenerators.ofFullyFaithful K (𝟭 X.C) (Functor.FullyFaithful.ofFullyFaithful _)
    (fun i => (labelEquiv K X.C i).rep) (labelEquiv K X.C) (fun _ => Iso.refl _)
    (split_of_isAlgClosed X.C K) (IsMultifusionCategory.semisimple (k:=K))

@[instance_reducible] def extended : BraidedFusionCategory L D := by
  let := fusion L (family X)
  exact BraidedFusionCategory.ofExisting L D

attribute [local instance] extended

def common : CommonBraidedForm K L X.C D where
  K := K
  B := X.C
  left := {
    field := RingHom.id K, F := 𝟭 X.C
    map_smul := fun _ _ => rfl
    finrank := fun _ _ => rfl }
  right := {
    field := algebraMap K L, F := J
    map_smul := of_smul K L X.C
    finrank := fun U V => (ScalarExtension.finrank (K:=K) L U V).symm }
  labels := (labelEquiv K X.C).symm.trans (simpleEquiv L (family X))
  lift i := (family X).obj ((labelEquiv K X.C).symm i)
  leftIso i := eqToIso (congrArg SimpleClass.rep ((labelEquiv K X.C).apply_symm_apply i).symm)
  rightIso i := repIso L (family X) ((labelEquiv K X.C).symm i)

abbrev model : Model L := ofCategory L D ((common L X).nondegenerate_iff.mp X.nd)

omit [CharZero L] in
theorem dimension (V : X.C) : fusionFPDim L ((J).obj V) = fusionFPDim K V := by
  let := SimpleClass.fintype K X.C
  let := SimpleClass.fintype L D
  let q := common L X
  rw [fusionFPDim_sum_simples,fusionFPDim_sum_simples K,← q.labels.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← q.fpDim]
  have e := (Linear.homCongr L (q.rightIso i) (Iso.refl ((J).obj V))).finrank_eq
  exact congrArg (fun n : ℕ => (n:ℝ) * fusionFPDim K i.rep)
    (e.trans ((q.right.finrank _ V).symm.trans
      (Linear.homCongr K (q.leftIso i).symm (Iso.refl V)).finrank_eq))

omit [CharZero L] in
open scoped CategoryTheory.Obj in
theorem lagrangian : HasLagrangian (model L X) ↔ HasLagrangian X := by
  have g := (common L X).globalFPDim
  constructor
  · rintro ⟨B,⟨⟨h,c⟩,d⟩⟩
    let A : D := B.X
    let : MonObj ((J).obj A.right) := B.mon
    obtain ⟨M,t⟩ := etale_descent (K:=K) (L:=L) A.right h
    let := M
    refine ⟨Mon.mk A.right,⟨t,?_⟩,?_⟩
    · exact (ScalarExtension.finrank (K:=K) L (𝟙_ X.C) A.right).symm.trans c
    · exact (congrArg (· ^ 2) (dimension L X A.right)).symm.trans (d.trans g.symm)
  rintro ⟨A,⟨⟨⟨comm,sep⟩,c⟩,d⟩⟩
  let := (J).monObjObj A.X
  let := comm
  have et : IsEtaleAlgebraObject ((J).obj A.X) := ⟨inferInstance,sep.map (J) _⟩
  refine ⟨Mon.mk ((J).obj A.X),⟨et,?_⟩,?_⟩
  · exact (ScalarExtension.finrank (K:=K) L (𝟙_ X.C) A.X).trans c
  · exact (congrArg (· ^ 2) (dimension L X A.X)).trans (d.trans g)

theorem zero : classOf (model L X) = 0 ↔ classOf X = 0 := by
  rw [class_eq_zero_iff_hasLagrangian,class_eq_zero_iff_hasLagrangian,lagrangian]

end CatLib.Witt.ChangeField
