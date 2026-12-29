/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:38:03 +08:00
-/
module

public import CatLib.FusionRing.Dimension.CentralAverageRational
public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.TensorCategory.ProjectiveActions
public import CatLib.CategoryTheory.Monoidal.GrothendieckBiproduct
public import CatLib.FusionCategory.Finiteness.GrothendieckMaps
public import CatLib.FusionCategory.Center.Induction
public import CatLib.TensorCategory.Center.Finite

/-! # Rational surjectivity of the Grothendieck map of the center

Central induction realizes integral averaging on simple classes. Right
multiplication by the Casimir is invertible over ℚ, so central forgetting is
onto the rationalized center (EGNO Lemma 9.3.10).
-/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing
open CategoryTheory MonoidalCategory Limits Module
open scoped TensorProduct Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C]
local notation "K" => GrothendieckRing C

/-- The usual Grothendieck map of central forgetting takes values in the
ring-theoretic center, even for virtual objects. -/
theorem centralForget_mem_center (x : GrothendieckRing (Center C)) :
    mapTensor (Center.forget C) x ∈ Subring.center K := by
  rw [Subring.mem_center_iff]
  intro y
  change Commute y (mapTensor (Center.forget C) x)
  induction x using GrothendieckRing.induction_on with
  | neg_one => simp
  | add _ _ ha hb => rw [map_add]; exact ha.add_right hb
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul_right hb
  | of Z =>
    rw [mapTensor_of]
    induction y using GrothendieckRing.induction_on with
    | neg_one => simp
    | add _ _ ha hb => exact ha.add_left hb
    | mul _ _ ha hb => exact ha.mul_left hb
    | of Y =>
      change of Y * of Z.1 = of Z.1 * of Y
      rw [← of_tensor,← of_tensor]
      exact of_iso (Z.2.β Y).symm

/-- Central forgetting with the codomain restricted to the integral center. -/
def centralForget : GrothendieckRing (Center C) →+* Subring.center K :=
  (mapTensor (Center.forget C)).codRestrict _ centralForget_mem_center

@[simp] theorem centralForget_of (Z : Center C) : (centralForget (of Z) : K) = of Z.1 :=
  mapTensor_of _ _

section
variable (k : Type*) [Field k] [closed : IsAlgClosed k] [Linear k C] [fusion : IsFusionCategory k C]
    [simples : Fintype (SimpleClass C)]
local notation "B" => semisimpleBasedRingData k (IsMultifusionCategory.semisimple (C := C) k)

/-- Forgetting a centrally induced object adds up all its conjugates, as a
class in the integral Grothendieck ring. -/
theorem centralForget_induction (X : C) :
    (centralForget (of (FusionCenter.centralInductionObj k X)) : K) = (B).centralAverage (of X) := by
  rw [centralForget_of]
  change of (⨁ fun i : SimpleClass C => (i.rep ⊗ X) ⊗ i.repᘁ) = _
  rw [of_biproduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [of_tensor,of_tensor]
  have h : (B).basis ((B).dual i) = of (i.repᘁ : C) := by
    rw [← (B).anti_basis, show (B).basis i = of i.rep from compositionBasis_apply k i]
    exact congrArg MulOpposite.unop (dualHom_of k i.rep)
  rw [h, show (B).basis i = of i.rep from compositionBasis_apply k i]

/-- Every integral average lifts along central forgetting. The construction
extends central induction on objects additively to all virtual classes. -/
theorem exists_centralForget_average (x : K) :
    ∃ y : GrothendieckRing (Center C), (centralForget y : K) = (B).centralAverage x := by
  let y := ∑ i : SimpleClass C, (B).basis.repr x i • of (FusionCenter.centralInductionObj k i.rep)
  refine ⟨y,?_⟩
  have eq (i : SimpleClass C) : ((centralForget (C := C)) (of (FusionCenter.centralInductionObj k i.rep)) : K) =
      (B).centralAverage ((B).basis i) := by
    rw [show (B).basis i = of i.rep from compositionBasis_apply k i]
    exact centralForget_induction k i.rep
  change (Subring.center K).subtype (centralForget y) = _
  simp only [y,map_sum,map_zsmul]
  change ∑ i : SimpleClass C, (B).basis.repr x i • ((centralForget (of (FusionCenter.centralInductionObj k i.rep)) : K)) = _
  simp_rw [eq]
  conv_rhs => rw [← (B).basis.sum_repr x]
  unfold BasedRingData.centralAverage
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
  exact Finset.sum_comm

include closed fusion simples in
/-- EGNO 9.3.10. The rationalized map from the Grothendieck ring of the
Drinfeld center is onto the rationalization of the center of the ring. -/
theorem rationalCentralForget_surjective :
    Function.Surjective ((centralForget (C := C)).toAddMonoidHom.toIntLinearMap.baseChange ℚ) :=
  (B).rational_center_surjective centralForget (exists_centralForget_average k)

end
end CatLib.GrothendieckRing
