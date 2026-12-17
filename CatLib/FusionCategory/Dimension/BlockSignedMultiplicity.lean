/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:17:48 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockBalancedTensor
import all CatLib.TensorCategory.Pivotal.BalancedMultiplicity
import all CatLib.TensorCategory.Pivotal.PivotalDimension

/-! # Signed multiplicities in multifusion blocks

For a balanced lift the ratio to the chosen natural comparison is an
involution. Its positive eigenspaces on the multiplicity spaces count
intertwiners. The resulting signed multiplicity formula can be evaluated
at any component of the unit, independently of the balancing functional.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.BlockMorita
open FusionCenter PivotalPair
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [MultifusionCategory k C]

/-- The scalar component at a summand is linear in the original unit endomorphism. -/
def unitComponentLinear {U : C} [Simple U] (u : Retract U (𝟙_ C)) : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End U)) (split_of_isAlgClosed C k U)).symm.toLinearEquiv.toLinearMap.comp
    ((End.linearEquiv (R := k) (X := U)).symm.toLinearMap.comp
      ((Linear.rightComp k U u.r).comp (Linear.leftComp k (𝟙_ C) u.i)))

variable (l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (p : 𝟭 C ≅ doubleDual C)
    (good : ∀ i : SimpleClass C, measuredTrace k l _ (p.hom.app i.rep) ≠ 0 ∧ MeasuredBalanced k l (p.app i.rep))
    (T : PivotalPair C)
    (bal : ∀ f : T.obj ⟶ T.obj, l (leftQuantumTrace (f ≫ T.lift.hom)).asHom =
      l (leftQuantumTrace (fᘁ ≫ T.lift.invᘁ)).asHom)

omit [CharZero k] in
include l good bal in
private theorem ratio_involution : ratio p T ≫ ratio p T = 𝟙 _ := by
  have e := balanced_ratio_of_functional k l p good T.lift bal
  calc
    _ = ((p.app T.obj).hom ≫ T.lift.inv) ≫ ratio p T := e =≫ ratio p T
    _ = _ := by simp [ratio]

include good bal in
theorem measured_intertwiner_swap (i : SimpleClass C) :
    Module.finrank k (homSpace k (simplePair p i) T) = Module.finrank k (homSpace k T (simplePair p i)) :=
  (fixedIn k p T i).finrank_eq.trans ((simple_hom_finrank_swap k i.rep _).trans
    (fixedOut k p T (ratio_involution k l p good T bal) i).finrank_eq.symm)

omit [CharZero k] in
/-- The trace measured by any functional adds over the simple constituents. -/
theorem measured_natural_sum [Fintype (SimpleClass C)] (X : C) :
    measuredTrace k l X (p.hom.app X) = ∑ i : SimpleClass C,
      (Module.finrank k (i.rep ⟶ X) : k) * measuredTrace k l _ (p.hom.app i.rep) := by
  classical
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
  have dim (i : SimpleClass C) : Module.finrank k (i.rep ⟶ X) = ∑ j, if v j = i then 1 else 0 := by
    rw [SimpleClass.finrank_hom_of_decomposition k v e, finrank_endomorphism_simple_eq_one k,
      mul_one, Fintype.card_subtype, Finset.card_filter]
  change l (leftQuantumTrace (p.hom.app X)).asHom = _
  rw [naturalDimension_decomposition p e]
  rw [End.sum_asHom, map_sum]
  simp_rw [dim, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, measuredTrace]

/-- Difference of the positive and negative multiplicities. -/
def signedMultiplicity (A B : PivotalPair C) : ℤ :=
  2 * (Module.finrank k (homSpace k A B) : ℤ) - Module.finrank k (A.obj ⟶ B.obj)

include good bal in
theorem measured_signed_sum [Fintype (SimpleClass C)] (m : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) :
    measuredTrace k m _ T.lift.hom = ∑ i : SimpleClass C,
      (signedMultiplicity k (simplePair p i) T : k) * measuredTrace k m _ (p.hom.app i.rep) := by
  let h := ratio_involution k l p good T bal
  let j := kernel.ι (ratio p T - 𝟙 _)
  let r := fixedProj k p T h
  have decomp : T.lift.hom = (2 : k) • ((r ≫ j) ≫ p.hom.app T.obj) -
      (show T.obj ⟶ (doubleDual C).obj T.obj from p.hom.app T.obj) := by
    rw [← ratio_lift p T, show r ≫ j = _ from kernel.lift_ι _ _ _, Linear.smul_comp,
      Preadditive.add_comp, Category.id_comp]
    module
  have retract : measuredTrace k m _ ((r ≫ j) ≫ p.hom.app T.obj) =
      measuredTrace k m _ (p.hom.app (kernel (ratio p T - 𝟙 _))) := by
    apply congrArg m
    apply congrArg End.asHom
    rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc, ← p.hom.naturality r,
      Functor.id_map, ← Category.assoc, show j ≫ r = 𝟙 _ from fixed_split k p T h, Category.id_comp]
  rw [decomp, map_sub, map_smul, retract]
  let K := kernel (ratio p T - 𝟙 T.obj)
  change (2 : k) • measuredTrace k m K (p.hom.app K) - measuredTrace k m T.obj (p.hom.app T.obj) = _
  rw [measured_natural_sum k m p K, measured_natural_sum k m p T.obj, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [signedMultiplicity, (fixedIn k p T i).finrank_eq, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  dsimp only [K, simplePair]
  ring

end CatLib.BlockMorita
