/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:58:48 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointGraph
public import CatLib.Classification.RankFive.Modular.AdjointMultiplicity
public import CatLib.Classification.RankFive.Modular.AdjointOperator
public import CatLib.Classification.RankFive.Modular.AdjointRigidity
public import CatLib.FusionCategory.Braid.Tower.ThirdPower
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # The Hecke tower for the adjoint A₂ rule

The spectrum determines the quadratic relation. The directed path test
proves fullness in all degrees. The cube has an isolated unit line.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def parameters (w : ℂ) : Parameters := ⟨1 + w + w⁻¹,w,w^2 - w^3,1⟩

def shapeOf (w : ℂ) (nw : w ≠ 0) : Shape := .hecke (Units.mk0 (w^5) (pow_ne_zero _ nw))

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "X" => SimpleClass.rep (e 3)
local notation "q" => twistScalar ℂ r (e 3)
include h

def skein : Skein (parameters q) X (shapeOf q ((primitive h r).ne_zero (by decide))) where
  ribbon := r
  unit := ()
  dim := by rw [ribbonTrace_id_eq_ribbonSimpleDimension]; exact dim h r
  nonzero := by
    change 1 + q + q⁻¹ ≠ 0
    rw [← dim h r]
    exact ribbonSimpleDimension_ne_zero r _
  twist := by rw [ribbonTrace_self_braiding,dim h r]; rfl
  square := by
    change _ = (q ^ 5) • 𝟙 _ + (q ^ 2 - q ^ 3) • _ + (1:ℂ) • (0 : X ⊗ X ⟶ X ⊗ X)
    rw [smul_zero,add_zero,quadratic h r]
  eigen := by simp [shapeOf,Shape.cut]
  active := one_ne_zero

theorem spans : (skein h r).Spans := by
  intro R closed up cross _
  refine full_by_paths (r:=r) ?_ ?_ R closed up cross ?_
  · intro n j _ i k a b eq
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨k,rfl⟩ := e.surjective k
    rw [edge h] at a b
    apply congrArg e
    exact (by decide : ∀ i j k, 0 < rule j 3 i → 0 < rule j 3 k →
      degree k = degree i → k = i) i j k a b ((twist_eq h r k i).mp eq)
  · intro n j _ i
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [multiplicity h]
    exact (by decide : ∀ j i, rule j 3 i ≤ 1) j i
  exact fun n i _ _ _ => .inr (paths h r n i)

theorem cube_unit : UnitLine r ((X ⊗ X) ⊗ X) := by
  refine ⟨?_,isolated h r⟩
  exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl _)).finrank_eq.trans
    (cube_unit_rank h)

private theorem exists_skein {w : ℂ} (nw : w ≠ 0) (eq : q = w) :
    ∃ a : Skein (parameters w) X (shapeOf w nw), a.Spans ∧ UnitLine a.ribbon ((X ⊗ X) ⊗ X) := by
  subst w
  exact ⟨skein h r,spans h r,cube_unit h r⟩

/-- Equality of a single twist determines the braided category. -/
theorem compare_small {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {f : Fin 5 ≃ SimpleClass D} (k : categoryTable ℂ f = rule) (s : RibbonStructure D)
    (same : q = twistScalar ℂ s (f 3)) :
    ∃ F : LinearBraidedEquivalence ℂ C D, ∀ i,
      SimpleClass.equivOfEquivalence F.equiv (e i) = f i := by
  obtain ⟨b,hb,line⟩ := exists_skein k s ((primitive h r).ne_zero (by decide)) same.symm
  obtain ⟨F,lin,⟨br⟩,⟨six⟩⟩ := recognition_cube (spans h r) hb (cube_unit h r) line (covers h) (covers k)
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨{ equiv := F },labels_of_sixth h k F lin ⟨br.toMonoidal⟩ six⟩

end CatLib.AdjointThreeFour
