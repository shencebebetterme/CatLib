/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:51:02 +08:00
-/
import CatLib.FusionCategory.Fermionic.FieldKernel
import CatLib.FusionCategory.SuperWitt.Stabilization
import CatLib.FusionCategory.SuperWitt.DeligneSuperization

/-! # Ground field, order of an Ising class and superization -/

open CategoryTheory CatLib

noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

example : Nonempty (Witt.isingSubgroup k ≃+ ZMod 16) ∧
    Witt.isingSubgroup k ≤ (SuperWitt.baseChange k).ker :=
  ⟨Witt.ising_cyclic k, Witt.isingSubgroup_le_ker k⟩

example {X : Witt.Model k} (d : fusionGlobalFPDim (C := X.C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    addOrderOf (Witt.classOf X) = 16 ∧ SuperWitt.baseChange k (Witt.classOf X) = 0 ∧
    ∃ j : LinearBraidedEmbedding k (SVec k) X.C,
      SuperWitt.IsMinimalExtension (SuperWitt.sVec k) X j :=
  ⟨X.order_of_ising d np, X.baseChange_ising d np, X.ising_marking d np⟩

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
example {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (dim : fusionGlobalFPDim (C := C) k = 4) (np : ¬ IsPointedTensorCategory (C := C)) :
    IsMugerNondegenerate C ∧ ∃ X : Witt.Model k, Nonempty (LinearBraidedEquivalence k C X.C) ∧
      (SuperWitt.baseChange k).ker = AddSubgroup.zmultiples (Witt.classOf X) :=
  SuperWitt.kernel_generated_by_ising dim np

example : IsAddCyclic (SuperWitt.baseChange k).ker ∧ Nat.card (SuperWitt.baseChange k).ker = 16 :=
  ⟨SuperWitt.isAddCyclic_ker k,SuperWitt.card_ker_over k⟩

example (B : SuperWitt.Model k) (a : WittGroup k) :
    SuperWitt.baseChange k a = SuperWitt.classOf B ↔
      ∃ (U : Witt.Model k) (i : LinearBraidedEmbedding k B.C U.C),
        SuperWitt.IsMinimalExtension B U i ∧ Witt.classOf U = a :=
  SuperWitt.baseChange_eq_classOf_iff_over B a

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
example {K M : Type} [Field K] [Field M] [CharZero K] [CharZero M]
    [IsAlgClosed K] [IsAlgClosed M] [Algebra K k] [Algebra K M] (a : WittGroup k) :
    SuperWitt.ChangeField.transport K k M (SuperWitt.baseChange k a) =
      SuperWitt.baseChange M (Witt.ChangeField.transport K k M a) :=
  SuperWitt.ChangeField.transport_baseChange K k M a

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
example (X Y : SuperWitt.Model k) :
    SuperWitt.classOf X = SuperWitt.classOf Y ↔ SuperWitt.StablyEquivalent X Y :=
  SuperWitt.class_eq_iff_stablyEquivalent X Y

open CatLib.TensorCategory

example {L : Type*} [Field L] [IsAlgClosed L] [CharZero L] (X : Witt.Model L)
    (P : SuperWitt.Model L) (T : X.C × SVec L ⥤ P.C) [T.Monoidal]
    (h : IsDeligneProduct L T) (hb : IsProdBraided T) :
    SuperWitt.baseChange L (Witt.classOf X) = SuperWitt.classOf P :=
  SuperWitt.baseChange_of_deligne X P T h hb
