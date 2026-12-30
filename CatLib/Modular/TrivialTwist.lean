/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:13:38 +08:00
-/
module

public import CatLib.Modular.PositiveTwist
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.TensorCategory.Ribbon.Vafa.Channels

/-! # Detecting a trivial twist on fusion channels

If tensoring with a centralizing simple fixes a constituent, the
centralizing simple has twist one. Triviality on all simples implies
symmetry by naturality and balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (r : RibbonStructure C)

/-- The fixed constituent need not exhaust the tensor product. -/
theorem twist_one_of_fixed_channel {i j : SimpleClass C} (c : Centralizes i.rep j.rep)
    {u : j.rep ⟶ i.rep ⊗ j.rep} (hu : u ≠ 0) : twistScalar k r i = 1 := by
  have n : u ≫ r.θ.hom.app (i.rep ⊗ j.rep) = r.θ.hom.app j.rep ≫ u :=
    r.θ.hom.naturality u
  erw [scalarTwist_tensor r c (twistScalar_smul_id k r i).symm
    (twistScalar_smul_id k r j).symm, ← twistScalar_smul_id k r j, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id, Category.id_comp] at n
  exact mul_right_cancel₀ (Vafa.twistUnit k r j).ne_zero
    ((smul_left_injective k hu n).trans (one_mul _).symm)

theorem twist_one_of_simples (h : ∀ i : SimpleClass C, twistScalar k r i = 1)
    (A : C) : r.θ.hom.app A = 𝟙 A := by
  apply hom_ext_from_simple k
  intro i u
  have eq : u ≫ r.θ.hom.app A = r.θ.hom.app i.rep ≫ u := r.θ.hom.naturality u
  rw [eq,← twistScalar_smul_id k r i,h i,one_smul]
  simp only [Functor.id_obj,Category.id_comp,Category.comp_id]

theorem symmetric_of_twist_one (h : ∀ i : SimpleClass C, twistScalar k r i = 1)
    (X Y : C) : Centralizes X Y := by
  have eq := r.tensor X Y
  simp only [twist_one_of_simples k r h,Functor.id_obj,id_tensorHom,
    whiskerLeft_id,Category.comp_id] at eq
  exact eq.symm

end CatLib.FusionCenter
