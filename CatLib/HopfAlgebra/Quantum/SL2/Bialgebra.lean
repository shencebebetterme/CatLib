/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:59:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Coproduct

/-! # The bialgebra of quantum sl₂ (EGNO 5.6.2) -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open QuantumSL2Generator
variable {k : Type*} [Field k] (q : kˣ)
local notation "U" => QuantumSL2 q
local notation "e" => gen q E
local notation "f" => gen q F
local notation "t" => gen q K
local notation "s" => gen q Kinv

open TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- Equality of the algebra maps is tested on the four generators. -/
instance bialgebra : Bialgebra k U := by
  refine Bialgebra.ofAlgHom (coproduct q) (augmentation q) ?_ ?_ ?_
  · apply hom_ext (B := U ⊗[k] (U ⊗[k] U)) q
    intro i
    cases i <;> simp only [AlgHom.comp_apply, delta, coproduct_gen, map_add,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      Algebra.TensorProduct.one_def, add_tmul, tmul_add] <;> rfl
  · apply hom_ext (B := k ⊗[k] U) q
    intro i
    cases i <;> simp only [AlgHom.comp_apply, coproduct_gen, delta, map_add,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, augmentation_gen, epsilon,
      zero_tmul, zero_add] <;> rfl
  · apply hom_ext (B := U ⊗[k] k) q
    intro i
    cases i <;> simp only [AlgHom.comp_apply, coproduct_gen, delta, map_add,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, augmentation_gen, epsilon,
      tmul_zero, add_zero] <;> rfl

@[simp] theorem comul_gen (i : QuantumSL2Generator) :
    Coalgebra.comul (R := k) (gen q i) = delta q i := coproduct_gen q i

@[simp] theorem counit_gen (i : QuantumSL2Generator) :
    Coalgebra.counit (R := k) (gen q i) = epsilon i := augmentation_gen q i

theorem isGroupLike_K : IsGroupLikeElem k t :=
  ⟨counit_gen q K, comul_gen q K⟩

theorem isSkewPrimitive_E : Coalgebra.IsSkewPrimitiveElem k 1 t e :=
  ⟨counit_gen q E, (comul_gen q E).trans (add_comm _ _)⟩

theorem isSkewPrimitive_F : Coalgebra.IsSkewPrimitiveElem k s 1 f :=
  ⟨counit_gen q F, (comul_gen q F).trans (add_comm _ _)⟩

end CatLib.QuantumSL2
