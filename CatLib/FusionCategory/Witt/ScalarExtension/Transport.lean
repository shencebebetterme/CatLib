/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:42:25 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Equivalence
public import CatLib.FusionCategory.Witt.WeakGeneration

/-! # Witt transport through a common algebraically closed field -/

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

attribute [local instance] extended ScalarExtension.linear
variable (M : Type) [Field M] [IsAlgClosed M] [CharZero M] [Algebra K M]

/-- The identification for two specified field embeddings. -/
def transport (K L M : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] [CharZero L] [Algebra K L]
    [Field M] [IsAlgClosed M] [CharZero M] [Algebra K M] :
    WittGroup L ≃+ WittGroup M :=
  (equivalence (K:=K) L).symm.trans (equivalence (K:=K) M)

theorem transport_class {Y : Model L} {X : Model K}
    (E : LinearBraidedEquivalence L (model L X).C Y.C) :
    transport K L M (classOf Y) = classOf (model M X) := by
  rw [← of_equivalence (X:=model L X) (Y:=Y) E,← equivalence_class]
  exact (congrArg (equivalence (K:=K) M)
    ((equivalence (K:=K) L).symm_apply_apply (classOf X))).trans (equivalence_class M X)

omit [CharZero L] [CharZero M] in
/-- A chosen common representative preserves the global Perron dimension
and pointedness, including the negative test in the definition of Ising. -/
theorem properties {Y : Model L} {X : Model K}
    (E : LinearBraidedEquivalence L (model L X).C Y.C) :
    fusionGlobalFPDim (C:=(model M X).C) M = fusionGlobalFPDim (C:=Y.C) L ∧
    (IsPointedTensorCategory (C:=(model M X).C) ↔ IsPointedTensorCategory (C:=Y.C)) := by
  have h := (common M X).globalFPDim.symm.trans ((common L X).globalFPDim.trans
    (fusionGlobalFPDim_equivalence L E.equiv))
  refine ⟨h,?_⟩
  let := SimpleClass.fintype M (model M X).C
  let := SimpleClass.fintype L Y.C
  let e := (common M X).labels.symm.trans
    ((common L X).labels.trans (SimpleClass.equivOfEquivalence E.equiv))
  rw [pointed_iff_globalFPDim_eq_rank M,pointed_iff_globalFPDim_eq_rank L,h,
    Fintype.card_congr e]

theorem weak {X : Model L} (w : IsWeaklyGroupTheoreticalFusion L X.C) :
    transport K L M (classOf X) ∈ pointedSubgroup M ⊔ isingSubgroup M := by
  rcases pointed_or_single_ising (Z:=X) w with ⟨B,p,e⟩ | ⟨B,I,p,d,np,e⟩
  · obtain ⟨P,⟨F⟩⟩ := exists_form (K:=K) L B
    rw [e,transport_class L M (Y:=B) (X:=P) F]
    exact AddSubgroup.mem_sup.mpr ⟨_,pointed_mem (X:=model M P)
      ((properties L M (Y:=B) (X:=P) F).2.mpr p),0,(isingSubgroup M).zero_mem,add_zero _⟩
  obtain ⟨P,⟨F⟩⟩ := exists_form (K:=K) L B
  obtain ⟨J,⟨G⟩⟩ := exists_form (K:=K) L I
  rw [e,map_add,transport_class L M (Y:=B) (X:=P) F,transport_class L M (Y:=I) (X:=J) G]
  have a := properties L M (Y:=I) (X:=J) G
  exact AddSubgroup.mem_sup.mpr ⟨_,pointed_mem (X:=model M P)
    ((properties L M (Y:=B) (X:=P) F).2.mpr p),_,
    AddSubgroup.subset_closure ⟨model M J,a.1.trans d,mt a.2.mp np,rfl⟩,rfl⟩

end CatLib.Witt.ChangeField
