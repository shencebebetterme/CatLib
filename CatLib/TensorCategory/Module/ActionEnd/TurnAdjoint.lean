/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:15:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ReverseLink

/-! # Comparing the Fourier transforms for the two braidings -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

local notation "R" => reverseBraiding C
local notation "qr" => @Q k _ C _ _ R
local notation "pr" => @insert k _ C _ _ R
local notation "tr" => @test C _ _ R

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "t⁻" => Iso.inv (twistOperator k C r)
local notation "θ" => r.θ.hom.app
local notation "m" => multiply k C
local notation "g" => turn k C


variable {k C} {l : obj k C ⟶ 𝟙_ C}
local notation "s" => fourier k C l
local notation "sr" => @fourier k _ C _ _ R l

omit [BraidedCategory C] in
theorem adjoint_ext (h : PerfectEvaluation (m ≫ l)) {f j : A ⟶ A}
    (e : f ▷ A ≫ m ≫ l = j ▷ A ≫ m ≫ l) : f = j := by
  obtain ⟨q,hq⟩ := h.pairing
  apply cap_ext q
  rw [hq,e]

theorem turn_adjoint (h : PerfectEvaluation (m ≫ l)) :
    ∃ z : A ⟶ A, z ▷ A ≫ m ≫ l = A ◁ g ≫ m ≫ l := by
  obtain ⟨q,hq⟩ := h.pairing
  let : HasRightDual A := { rightDual := A, exact := q }
  refine ⟨rightAdjointMate g,?_⟩
  rw [← hq]
  exact rightAdjointMate_comp_evaluation g

theorem turn_adjoint_square (h : PerfectEvaluation (m ≫ l)) {z : A ⟶ A}
    (e : z ▷ A ≫ m ≫ l = A ◁ g ≫ m ≫ l) : z ≫ z = θ A := by
  apply adjoint_ext h
  rw [comp_whiskerRight,assoc,e,← whisker_exchange_assoc,e,← whiskerLeft_comp_assoc,
    turn_square k C r]
  exact twist_cap k C r (m ≫ l)

theorem turn_adjoint_comm (h : PerfectEvaluation (m ≫ l)) {z : A ⟶ A}
    (e : z ▷ A ≫ m ≫ l = A ◁ g ≫ m ≫ l) : z ≫ t = t ≫ z := by
  have j : t ▷ A ≫ m ≫ l = A ◁ t ≫ m ≫ l := by rw [mul_twist_assoc,twist_after_mul_assoc]
  apply adjoint_ext h
  rw [comp_whiskerRight,assoc,j,← whisker_exchange_assoc,e,← whiskerLeft_comp_assoc,
    comp_whiskerRight,assoc,e,← whisker_exchange_assoc,j,← whiskerLeft_comp_assoc,turn_twist]

theorem reverse_fourier {z : A ⟶ A} (e : z ▷ A ≫ m ≫ l = A ◁ g ≫ m ≫ l) :
    sr = z ≫ s := by
  change contract k C l qr = z ≫ contract k C l (Q k C)
  rw [← turn_Q]
  have j : ∀ q : 𝟙_ C ⟶ A ⊗ A, contract k C l q =
      (ρ_ A).inv ≫ A ◁ q ≫ (α_ _ _ _).inv ≫ (m ≫ l) ▷ A ≫ (λ_ A).hom := by
    intro q
    rw [contract,comp_whiskerRight,assoc]
  rw [j,j,whiskerLeft_comp,assoc,associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,← e,comp_whiskerRight,assoc,← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc,rightUnitor_inv_naturality_assoc]

end CatLib.AdjointEnd
