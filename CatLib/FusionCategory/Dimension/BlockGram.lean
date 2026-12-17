/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:25:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockTraceTensor
public import CatLib.FusionCategory.Dimension.BlockSignedMultiplicity
public import CatLib.FusionCategory.Dimension.TotalPositivity
import all CatLib.TensorCategory.Pivotal.BalancedMultiplicity
public import CatLib.TensorCategory.Pivotal.PairedTrace

/-! # A Gram matrix for the squared norm of a multifusion simple

The signed tensor matrix sends the dimension vector of the source endpoint
to a multiple of the target dimension vector. Its transpose takes the latter
back. The product of the two scalars is the squared norm in the block.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Matrix
namespace CatLib.BlockMorita
open FusionCenter PivotalPair
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [MultifusionCategory k C]

omit [CharZero k] in
private theorem component_apply {U : C} [Simple U] (u : Retract U (𝟙_ C)) (z : End (𝟙_ C)) :
    unitComponentLinear k u z.asHom = unitComponent k u z := by
  let E := AlgEquiv.ofBijective (Algebra.ofId k (End U)) (split_of_isAlgClosed C k U)
  exact congrArg (fun f => E.symm (End.of f)) (Category.assoc u.i z.asHom u.r)

private theorem signed_character [Fintype (SimpleClass C)] (l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k)
    (p : 𝟭 C ≅ doubleDual C) (good : ∀ i : SimpleClass C,
      measuredTrace k l _ (p.hom.app i.rep) ≠ 0 ∧ MeasuredBalanced k l (p.app i.rep))
    (X : PivotalPair C) [Simple X.obj] (hX : MeasuredBalanced k l X.lift)
    {U V : C} [Simple U] [Simple V] (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))
    (act : ∀ z, rightUnitAction z X.obj = unitComponent k v (End.of z) • 𝟙 X.obj) (j : SimpleClass C) :
    ∑ t : SimpleClass C, (signedMultiplicity k (simplePair p t) (X ⊗ simplePair p j) : k) *
        unitComponent k u (leftQuantumTrace (p.hom.app t.rep)) =
      unitComponent k u (leftQuantumTrace X.lift.hom) * unitComponent k v (leftQuantumTrace (p.hom.app j.rep)) := by
  have eq := measured_signed_sum k l p good (X ⊗ simplePair p j)
    (measured_tensor_balanced (X := X.obj) (Y := j.rep) k l X.lift (p.app j.rep) hX (good j).2) (unitComponentLinear k u)
  have hdim := leftQuantumTrace_tensor_of_right_action (X := X.obj) (Y := j.rep) k X.lift.hom
    (p.hom.app j.rep) _ (act (leftQuantumTrace (p.hom.app j.rep)).asHom)
  have ev := congrArg (unitComponentLinear k u) hdim
  rw [map_smul, smul_eq_mul, mul_comm] at ev
  simpa only [measuredTrace, LinearMap.coe_mk, AddHom.coe_mk, component_apply] using eq.symm.trans ev

private theorem signed_reciprocity (l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (p : 𝟭 C ≅ doubleDual C)
    (good : ∀ i : SimpleClass C, measuredTrace k l _ (p.hom.app i.rep) ≠ 0 ∧ MeasuredBalanced k l (p.app i.rep))
    (i j t : SimpleClass C) :
    signedMultiplicity k (simplePair p t) (dual (simplePair p i) ⊗ simplePair p j) =
      signedMultiplicity k (simplePair p j) (simplePair p i ⊗ simplePair p t) := by
  let X := simplePair p i
  let D := dual X
  let J := simplePair p j
  let T := simplePair p t
  let := simple_rightDual k i.rep
  have ht := measured_tensor_balanced (X := (i.repᘁ : C)) (Y := j.rep) k l (dualIso (p.app i.rep)).symm (p.app j.rep)
    (MeasuredBalanced.dual k l (good i).2) (good j).2
  have hpos : Module.finrank k (homSpace k T (D ⊗ J)) = Module.finrank k (homSpace k J (X ⊗ T)) :=
    (measured_intertwiner_swap k l p good (D ⊗ J) ht t).trans (homReciprocity k J X T).finrank_eq
  have hall : Module.finrank k (t.rep ⟶ (i.repᘁ : C) ⊗ j.rep) =
      Module.finrank k (j.rep ⟶ i.rep ⊗ t.rep) :=
    (simple_hom_finrank_swap k t.rep _).trans (tensorLeftHomLinearEquiv k j.rep i.rep (i.repᘁ : C) t.rep).finrank_eq
  unfold signedMultiplicity
  rw [hpos]
  exact congrArg (_ - ·) (congrArg ((↑) : ℕ → ℤ) hall)

variable {U V : C} [Simple U] [Simple V] (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

omit [CharZero k] in
private theorem norm_product {X : C} [Simple X] (s : X ≅ (doubleDual C).obj X) :
    blockNormOfIso k u v s = unitComponent k u (leftQuantumTrace s.hom) *
      unitComponent k v (leftQuantumTrace (rightAdjointMate s.inv)) := by
  have h := dualQuantumTrace_eq_closure s (𝟙 X)
  simp only [rightAdjointMate_id, whiskerLeft_id, Category.id_comp] at h
  exact congrArg (unitComponent k u (leftQuantumTrace s.hom) * ·)
    (congrArg (unitComponent k v) (End.ext h.symm))

/-- The squared norm of every simple in every nonzero multifusion block is a
totally positive algebraic integer in characteristic zero. -/
theorem blockNorm_totallyPositive {i : SimpleClass C} (hi : block u v i.rep) :
    IsTotallyPositiveAlgebraic (blockNorm k u v i) ∧ IsIntegral ℤ (blockNorm k u v i) := by
  classical
  let := SimpleClass.fintype k C
  obtain ⟨l,p,hp⟩ := exists_balanced_functional (C := C) k
  let a := unitComponent k u (leftQuantumTrace (p.hom.app i.rep))
  let b := unitComponent k v (leftQuantumTrace (dual (simplePair p i)).lift.hom)
  let du (t : SimpleClass C) := unitComponent k u (leftQuantumTrace (p.hom.app t.rep))
  let dv (t : SimpleClass C) := unitComponent k v (leftQuantumTrace (p.hom.app t.rep))
  let M : Matrix (SimpleClass C) (SimpleClass C) ℤ :=
    fun j t => signedMultiplicity k (simplePair p t) (simplePair p i ⊗ simplePair p j)
  let : Simple (simplePair p i).obj := inferInstanceAs (Simple i.rep)
  have forward : (M.map (Int.castRingHom k)) *ᵥ du = a • dv :=
    funext fun j => signed_character k l p hp (simplePair p i) (hp i).2 u v (rightUnitAction_of_column k v hi.2) j
  let : Simple (dual (simplePair p i)).obj := simple_rightDual k i.rep
  have reverse : (M.map (Int.castRingHom k))ᵀ *ᵥ dv = b • du := by
    funext j
    have e := signed_character k l p hp (dual (simplePair p i)) (MeasuredBalanced.dual k l (hp i).2) v u
      (rightUnitAction_dual_of_row k u hi.1) j
    change ∑ t : SimpleClass C, (M t j : k) * dv t = b * du j
    simpa only [signed_reciprocity k l p hp i j] using e
  have prod : blockNorm k u v i = a * b :=
    (blockNormOfIso_independent (X := i.rep) k u v _ (p.app i.rep)).trans (norm_product (X := i.rep) k u v _)
  have vne : dv ≠ 0 := by
    let j := SimpleClass.of V
    have hj : block v v j.rep := block_of_retract v v (Retract.ofIso (SimpleClass.repOfIso V))
      ⟨unit_row k v, (columnUnit k v).property⟩
    have ne := blockNorm_ne_zero k v v hj
    have q : blockNorm k v v j = dv j * unitComponent k v (leftQuantumTrace (rightAdjointMate (p.inv.app j.rep))) :=
      (blockNormOfIso_independent (X := j.rep) k v v _ (p.app j.rep)).trans (norm_product (X := j.rep) k v v _)
    intro eq
    apply ne
    exact q.trans (by rw [show dv j = 0 from congrFun eq j, zero_mul])
  apply gramEigenvalue_totallyPositive k M dv vne _ (blockNorm_ne_zero k u v hi)
  rw [map_mul, ← Matrix.mulVec_mulVec, prod]
  change (M.map (Int.castRingHom k)) *ᵥ ((M.map (Int.castRingHom k))ᵀ *ᵥ dv) = _
  rw [reverse, Matrix.mulVec_smul, forward, smul_smul, mul_comm]

end CatLib.BlockMorita
