/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:08:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ReadLink

/-! # The cubic Lyubashenko relation for the adjoint end -/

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

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "u" => twistElement k C r
local notation "θ" => r.θ.hom.app

local notation "m" => multiply k C


def contract (l : A ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A :=
  (ρ_ A).inv ≫ A ◁ q ≫ (α_ _ _ _).inv ≫ m ▷ A ≫ l ▷ A ≫ (λ_ A).hom

omit [BraidedCategory C] in
theorem contract_map (l : A ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ A ⊗ A) (f : A ⟶ A) :
    contract k C l (q ≫ A ◁ f) = contract k C l q ≫ f := by
  simp only [contract,whiskerLeft_comp,assoc,associator_inv_naturality_right_assoc,
    whisker_exchange_assoc,leftUnitor_naturality]

theorem contract_twist (l : A ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ A ⊗ A) :
    contract k C l (q ≫ t ▷ A) = t ≫ contract k C l q := by
  simp only [contract,whiskerLeft_comp,assoc,associator_inv_naturality_middle_assoc]
  rw [← comp_whiskerRight_assoc,mul_twist,twist_after_mul,comp_whiskerRight,assoc,
    ← associator_inv_naturality_left_assoc,whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

variable {k C} {l : obj k C ⟶ 𝟙_ C} {c : k}
local notation "s" => fourier k C l

theorem modular_braid (h : Invariant k C l) (hc : u ≫ l = c • 𝟙 _) :
    t ≫ s ≫ t ≫ s ≫ t = c • s := by
  have d := congrArg (contract k C l) (fourier_link r h hc)
  rw [MonoidalCategory.tensorHom_def,assoc,← assoc,← assoc,contract_map,contract_map,contract_twist,
    assoc,assoc] at d
  refine d.trans ?_
  simp only [contract,fourier,MonoidalLinear.whiskerLeft_smul,Linear.comp_smul,Linear.smul_comp]

open Limits
theorem gauss_unit (h : Invariant k C l) [IsIso (fourier k C l)] :
    ∃ c : kˣ, u ≫ l = (c : k) • 𝟙 _ := by
  obtain ⟨x,hx⟩ := (IsTensorCategory.unit_scalars (k := k) (C := C)).surjective (End.of (u ≫ l))
  have e : u ≫ l = x • 𝟙 _ := (congrArg End.asHom hx).symm
  refine ⟨Units.mk0 x ?_,e⟩
  intro z
  have j := modular_braid r h e
  rw [z,zero_smul] at j
  have g := (cancel_epi (t ≫ s ≫ t ≫ s ≫ t)).mp
    (show (t ≫ s ≫ t ≫ s ≫ t) ≫ 𝟙 A = (t ≫ s ≫ t ≫ s ≫ t) ≫ 0 by
      rw [comp_id,comp_zero,j])
  have y := twistElement_act k C r (𝟙_ C)
  rw [← comp_id u,g,comp_zero] at y
  simp only [MonoidalPreadditive.zero_whiskerRight,zero_comp] at y
  let := RingCategory.simpleUnit (C := C) k
  exact (Simple.not_isZero (𝟙_ C)) (IsZero.of_epi_eq_zero _ y.symm)

theorem modular_cube (h : Invariant k C l) [IsIso (fourier k C l)] :
    ∃ c : kˣ, t ≫ s ≫ t ≫ s ≫ t ≫ s = (c : k) • (s ≫ s) := by
  obtain ⟨x,hx⟩ := gauss_unit r h
  exact ⟨x,by simpa only [assoc,Linear.smul_comp] using congrArg (· ≫ s) (modular_braid r h hx)⟩

end CatLib.AdjointEnd
