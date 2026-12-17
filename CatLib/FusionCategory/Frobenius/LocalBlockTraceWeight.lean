/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:39:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockOpposite
public import CatLib.FusionCategory.Dimension.BlockNonvanishing
import all CatLib.FusionCategory.Dimension.BlockGram

/-! # Expressing the balanced scalar trace on a fixed block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

open FusionCenter PivotalPair
attribute [local instance 2000] RightRigidCategory.rightDual

variable [Simple U] [Simple V] {W : A} [Simple W] (w : Retract W (𝟙_ A))
  (l : (𝟙_ A ⟶ 𝟙_ A) →ₗ[ℂ] ℂ) (p : 𝟭 A ≅ doubleDual A)
  (good : ∀ i : SimpleClass A, measuredTrace ℂ l _ (p.hom.app i.rep) ≠ 0 ∧
    MeasuredBalanced ℂ l (p.app i.rep))

/-- The scalar used to measure the unit at a specified endpoint. -/
def weight : ℂ := l (u.r ≫ u.i)

/-- The left trace of a supported object factors through its left
unit summand. Thus measuring it is multiplication by a fixed weight. -/
theorem measured_of_row {J : A} (hj : IsIso (u.i ▷ J)) (s : J ≅ (doubleDual A).obj J) :
    measuredTrace ℂ l J s.hom = weight u l * unitComponent ℂ u (leftQuantumTrace s.hom) := by
  let z := u.r ≫ u.i
  let t := (leftQuantumTrace s.hom).asHom
  have h : unitComponent ℂ u (End.of z) = 1 := by
    apply smul_left_injective ℂ (id_nonzero U)
    simpa [z] using unitComponent_spec ℂ u z
  let cup := η_ J (Jᘁ : A)
  have hc := leftUnitAction_naturality z cup
  rw [leftUnitAction_tensor, leftUnitAction_of_row ℂ u hj, h, one_smul, id_whiskerRight,
    Category.comp_id, leftUnitAction_unit] at hc
  have ht : z ≫ t = t := by
    change z ≫ cup ≫ _ ≫ _ = cup ≫ _ ≫ _
    rw [← Category.assoc, ← hc]
  have e := leftUnitAction_naturality z t
  rw [leftUnitAction_unit, ht] at e
  have eq : unitComponent ℂ u (leftQuantumTrace s.hom) • z = t := by
    have q := congrArg (fun f => u.r ≫ f ≫ u.i) (unitComponent_spec ℂ u t)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc, Category.assoc] at q
    change _ = u.r ≫ u.i ≫ t ≫ z at q
    rw [e, ← Category.assoc] at q
    exact q.trans ht
  change l t = _
  exact (congrArg l eq.symm).trans (by rw [map_smul, smul_eq_mul, mul_comm]; rfl)

def degree (i : SimpleClass A) : ℂ :=
  unitComponent ℂ u (leftQuantumTrace (p.hom.app i.rep))

def reverseDegree (i : SimpleClass A) : ℂ :=
  unitComponent ℂ v (leftQuantumTrace (rightAdjointMate (p.inv.app i.rep)))

include good in
theorem degree_balance {i : SimpleClass A} (hi : block u v i.rep) :
    weight u l * degree u p i = weight v l * reverseDegree v p i := by
  exact (measured_of_row u l hi.1 (p.app i.rep)).symm.trans
    ((good i).2.trans (measured_of_row v l (dual_row v hi.2) (dualIso (p.app i.rep)).symm))

theorem norm_eq_mul (i : SimpleClass A) :
    blockNorm ℂ u v i = degree u p i * reverseDegree v p i :=
  (blockNormOfIso_independent (X := i.rep) ℂ u v _ (p.app i.rep)).trans
    (norm_product (X := i.rep) ℂ u v (p.app i.rep))

include good in
theorem weight_ne_zero {i : SimpleClass A} (hi : block u v i.rep) : weight v l ≠ 0 := by
  have hn : weight v l * reverseDegree v p i ≠ 0 := by
    rw [← degree_balance u v l p good hi, ← show measuredTrace ℂ l _ (p.hom.app i.rep) =
      weight u l * degree u p i from measured_of_row u l hi.1 (p.app i.rep)]
    exact (good i).1
  exact left_ne_zero_of_mul hn

/-- The simple labels inside one block, indexed in the ambient category. -/
abbrev Labels := {i : SimpleClass A // block u v i.rep}

include good in
theorem weighted_dimension :
    letI := SimpleClass.fintype ℂ A
    weight v l * blockDimension ℂ u v =
      weight u l * ∑ t : Labels u v, degree u p t.val ^ 2 := by
  let := SimpleClass.fintype ℂ A
  unfold blockDimension
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ i : SimpleClass A,
      i ∈ Finset.univ.filter (fun i => block u v i.rep) ↔ block u v i.rep),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [norm_eq_mul u v p, mul_left_comm, ← degree_balance u v l p good t.property]
  ring

end CatLib.Frobenius.LocalBlock
