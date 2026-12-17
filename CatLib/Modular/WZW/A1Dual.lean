/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:56:47 +08:00
-/
module

public import CatLib.Modular.WZW.HighestRankOneTrace
public import CatLib.Modular.WZW.A1Step
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # Self-duality of the simple type A₁ alcove modules

The dual of the last vector in the divided lowering basis is a highest
vector in the contragredient. Both vanishing relations follow from the
integral degree bounds, including at a root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => DynkinType.A 1 le_rfl
variable {k : ℕ} (a : Weight A₁ k)

theorem highestModule_A1_dual_degree (j : Fin (a.val 0 + 1)) (i : Fin 1) :
    (a.highestModule_A1ᘁ).p.degree j i = -(a.val i - (j.val : ℤ) * 2) := rfl

theorem highestModule_A1_dual_highest :
    GradedHighest a.val (a.highestModule_A1ᘁ)
      ((a.highestModule_A1ᘁ).p.basis (Fin.last (a.val 0))) := by
  let l := Fin.last (a.val 0)
  have d : (a.highestModule_A1ᘁ).p.degree l = fun i => (a.val i : ℤ) := by
    funext i
    rw [Subsingleton.elim i 0, a.highestModule_A1_dual_degree]
    dsimp [l]
    omega
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, (a.highestModule_A1ᘁ).p.basis.ne_zero l, ?_⟩
  · exact d ▸ (a.highestModule_A1ᘁ).p.toral l
  · intro i n hn
    apply (a.highestModule_A1ᘁ).p.basis.ext_elem
    intro j
    rw [map_zero, Finsupp.zero_apply]
    by_contra h
    have e := congrFun ((a.highestModule_A1ᘁ).p.shift .pos i n l j h) i
    change Fin (a.val 0 + 1) at j
    rw [d, Pi.add_apply, DynkinType.displacement_pos, DynkinType.cartan_diag,
      a.highestModule_A1_dual_degree, Subsingleton.elim i 0] at e
    omega
  · intro i n hn
    apply (a.highestModule_A1ᘁ).p.basis.ext_elem
    intro j
    rw [map_zero, Finsupp.zero_apply]
    by_contra h
    have e := congrFun ((a.highestModule_A1ᘁ).p.shift .neg i n l j h) i
    change Fin (a.val 0 + 1) at j
    rw [d, Pi.add_apply, DynkinType.displacement_neg, DynkinType.cartan_diag,
      a.highestModule_A1_dual_degree] at e
    omega
  · rw [WeightBasis.proj_basis, ite_eq_left d]

/-- Rank-one self-duality in the integral weight category, before quotienting. -/
def simpleModuleDualIso_A1 :
    (a.simpleModule a.realizable_A)ᘁ ≅ a.simpleModule a.realizable_A := by
  let : Simple (a.highestModule_A1ᘁ) := simple_rightDual_of_simple ℂ a.highestModule_A1
  exact (dualIso a.simpleIso_A1).symm ≪≫
    (a.simpleIso a.realizable_A a.highestModule_A1_dual_highest).symm

/-- The simple vacuum in any type is the tensor unit. -/
def vacuumSimpleModuleIso (t : DynkinType) (k : ℕ)
    (h : Realizable (t.quantumDatum k) (vacuum t k).val) :
    (vacuum t k).simpleModule h ≅ 𝟙_ (t.WeightModules k) := by
  let : Simple (𝟙_ (t.WeightModules k)) := RingCategory.simpleUnit ℂ
  apply (vacuum t k).simpleIso h (x := (1 : ℂ))
  refine ⟨unit_boundedHighest (t.quantumDatum k), one_ne_zero (α := ℂ), ?_⟩
  have e := (WeightBasis.unit (t.quantumDatum k)).proj_basis 0 ()
  rw [ite_eq_left (show (WeightBasis.unit (t.quantumDatum k)).degree () = 0 from rfl),
    show (WeightBasis.unit (t.quantumDatum k)).basis () = (1 : ℂ) from
      Module.Basis.singleton_apply Unit ℂ ()] at e
  simp only [vacuum, Nat.cast_zero]
  exact e

end CatLib.WZW.Weight

namespace CatLib.WZW.A1Step
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => DynkinType.A 1 le_rfl
variable (k : ℕ)

/-- Self-duality descends to the negligible quotient. -/
def dualIso (a : Weight A₁ k) : a.projectedAlcoveA1ᘁ ≅ a.projectedAlcoveA1 := by
  letI := DynkinType.braidingA1 k
  let e : a.simpleRibbon_A1ᘁ ≅ a.simpleRibbon_A1 :=
    ((A₁).weightBalancing k).ribbonObjects.isoMk a.simpleModuleDualIso_A1
  exact ((A₁).ambientProjection k).mapIso e

def vacuumIso :
    (Weight.vacuum A₁ k).projectedAlcoveA1 ≅ 𝟙_ (DynkinType.AmbientQuotientA1 k) := by
  letI := DynkinType.braidingA1 k
  let e : (Weight.vacuum A₁ k).simpleRibbon_A1 ≅ 𝟙_ ((A₁).RibbonAmbient k) :=
    ((A₁).weightBalancing k).ribbonObjects.isoMk
      (Weight.vacuumSimpleModuleIso A₁ k (Weight.vacuum A₁ k).realizable_A)
  exact ((A₁).ambientProjection k).mapIso e

def zeroIso : V k 0 (Nat.zero_le k) ≅ 𝟙_ (DynkinType.AmbientQuotientA1 k) :=
  vacuumIso k

end CatLib.WZW.A1Step
