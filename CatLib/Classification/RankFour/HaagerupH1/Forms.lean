/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:22:19 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Dimension
public import CatLib.Classification.RankFour.DimensionOrbit
public import CatLib.Models.Haagerup.FusionRules
public import CatLib.FusionCategory.Grothendieck.MarkedClasses

/-! # The two Haagerup forms as actual scalar conjugates of the bimodule model -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open FusionTable TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "L" => Model.haagerupH1.table_laws
variable (P : Realization ℂ L)

open ModelDimension Polynomial
local notation "R" => principal Model.haagerupH1

theorem parameter_eq_iff (Q : Realization ℂ L) :
    parameter P = parameter Q ↔ IsTensorEquivalent ℂ P.C Q.C := by
  rw [← loopScalar_eq_iff]
  exact ⟨fun h => congrArg Parameter.a h,fun h => Parameter.ext h⟩

theorem based_parameter_iff (Q : Realization ℂ L) :
    P.identification.BasedEquivalent Q.identification ↔ parameter P = parameter Q :=
  (based_iff P Q).trans (parameter_eq_iff P Q).symm

theorem pivotal_parameter_iff (Q : Realization ℂ L)
    (p : PivotalStructure P.C) (q : PivotalStructure Q.C) :
    PivotallyEquivalent ℂ p q ↔ parameter P = parameter Q :=
  (PivotallyEquivalent.iff_tensor_of_unique ℂ p q (unique_pivot P)).trans
    (parameter_eq_iff P Q).symm

namespace Parameter

/-- The dimension equation and the simpler loop equation correspond by
an affine change of variable. -/
theorem dimension_eq_zero (x : ℂ) : aeval (15+9*x) R = 0 ↔ x^2 = x+3 := by
  have eq : aeval (15+9*x) R = 81 * (x^2 - (x+3)) := by
    simp only [principal,quadratic,map_add,map_mul,map_neg,map_pow,aeval_X,aeval_C]
    norm_num
    ring
  rw [eq,mul_eq_zero,sub_eq_zero]
  norm_num

abbrev Dimensions := {z : ℂ // aeval z R = 0}

def toDimension (p : Parameter) : Dimensions :=
  ⟨15+9*p.a,(dimension_eq_zero p.a).mpr p.sq⟩

def ofDimension (z : Dimensions) : Parameter where
  a := (z.val - 15)/9
  sq := by
    rw [← dimension_eq_zero,show 15 + 9 * ((z.val - 15)/9) = z.val by ring]
    exact z.property

def dimensions : Parameter ≃ Dimensions where
  toFun := toDimension
  invFun := ofDimension
  left_inv p := by ext; dsimp [toDimension,ofDimension]; ring
  right_inv z := by apply Subtype.ext; dsimp [toDimension,ofDimension]; ring

theorem card : Nat.card Parameter = 2 := by
  rw [Nat.card_congr dimensions,card_principal_roots,principal_degree]
  rfl

end Parameter

theorem dimension_parameter :
    TensorCategory.globalDim ℂ P.C = (parameter P).toDimension.val := global_dimension P

theorem conjugate_form (p : Parameter) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, parameter (P.conjugate σ.toRingEquiv) = p := by
  obtain ⟨σ,t⟩ := (Model.dimension_iff_conjugate
    (by decide : Model.haagerupH1 ≠ .fibonacciSquared) P _).mp p.toDimension.property
  refine ⟨σ,Parameter.dimensions.injective (Subtype.ext ?_)⟩
  exact (dimension_parameter _).symm.trans t

/-- Realize a quadratic parameter on the actual bimodule category of
the Haagerup algebra, by twisting its scalar action. -/
def representative (p : Parameter) : Realization.{1,0} ℂ L :=
  Haagerup.h1Realization.conjugate (conjugate_form Haagerup.h1Realization p).choose.toRingEquiv

theorem parameter_representative (p : Parameter) : parameter (representative p) = p :=
  (conjugate_form Haagerup.h1Realization p).choose_spec

theorem unique_representative :
    ∃! p, P.identification.BasedEquivalent (representative p).identification :=
  P.existsUnique_based_of_parameter representative parameter_representative
    (based_parameter_iff P)

theorem unique_form {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : Model.haagerupH1.Represents C) :
    ∃! p, IsTensorEquivalent ℂ C (representative p).C :=
  Realization.existsUnique_tensor_of_based h representative unique_representative
    (fun P i => based_iff P (representative i))

end CatLib.RankFour.HaagerupH1
