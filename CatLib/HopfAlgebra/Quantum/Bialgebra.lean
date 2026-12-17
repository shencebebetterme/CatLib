/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:55:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Coproduct

/-! # The bialgebra of a symmetrizable Cartan datum (EGNO 5.7.2) -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
open TensorProduct

/-- Coassociativity and the two counit laws hold on the algebra generators. -/
instance bialgebra : Bialgebra k (U D) := by
  refine Bialgebra.ofAlgHom (coproduct D) (augmentation D) ?_ ?_ ?_
  · apply hom_ext (S := U D ⊗[k] (U D ⊗[k] U D)) D
    intro a
    cases a <;> simp only [AlgHom.comp_apply, delta, coproduct_gen, map_add,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, Algebra.TensorProduct.one_def,
      add_tmul, tmul_add] <;> rfl
  · apply hom_ext (S := k ⊗[k] U D) D
    intro a
    cases a <;> simp only [AlgHom.comp_apply, coproduct_gen, delta, map_add,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, augmentation_gen, epsilon,
      zero_tmul, zero_add] <;> rfl
  · apply hom_ext (S := U D ⊗[k] k) D
    intro a
    cases a <;> simp only [AlgHom.comp_apply, coproduct_gen, delta, map_add,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, augmentation_gen, epsilon,
      tmul_zero, add_zero] <;> rfl

@[simp] theorem comul_gen (a : Generator ι) :
    Coalgebra.comul (R := k) (gen D a) = delta D a := coproduct_gen D a

@[simp] theorem counit_gen (a : Generator ι) :
    Coalgebra.counit (R := k) (gen D a) = epsilon k a := augmentation_gen D a

theorem isGroupLike_K (i : ι) : IsGroupLikeElem k (K D i) :=
  ⟨counit_gen D (.K i), comul_gen D (.K i)⟩

theorem isSkewPrimitive_E (i : ι) : Coalgebra.IsSkewPrimitiveElem k 1 (K D i) (E D i) :=
  ⟨counit_gen D (.E i), (comul_gen D (.E i)).trans (add_comm _ _)⟩

theorem isSkewPrimitive_F (i : ι) : Coalgebra.IsSkewPrimitiveElem k (Kinv D i) 1 (F D i) :=
  ⟨counit_gen D (.F i), (comul_gen D (.F i)).trans (add_comm _ _)⟩

end CatLib.QuantumGroup
