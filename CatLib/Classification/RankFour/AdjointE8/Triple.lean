/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:52:17 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Splitting
public import CatLib.Classification.RankFour.AdjointE8.Independent

/-! # All eight recouplings exist in every adjoint E₈ realization -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open Limits TensorRightComparison
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

/-- Multiplicities of the four normal forms in the trivalent cube. -/
structure CubeRanks (A Y : C) : Prop where
  unit : Module.finrank ℂ (𝟙_ C ⟶ (Y ⊗ Y) ⊗ Y) = 1
  scalar : Module.finrank ℂ (A ⟶ (Y ⊗ Y) ⊗ Y) = 1
  single : Module.finrank ℂ (Y ⟶ (Y ⊗ Y) ⊗ Y) = 3
  mixed : Module.finrank ℂ (A ⊗ Y ⟶ (Y ⊗ Y) ⊗ Y) = 3

namespace Splitting
variable (S : Splitting A Y)
local notation "U" => atom A
local notation "V" => atom Y
local notation "UV" => prod U V
local notation "UU" => prod U U
local notation "VV" => prod V V
local notation "VVV" => prod VV V

set_option maxHeartbeats 2400000

/-- The left paths are bases in the regular representation.  The right paths
are translations as well, so they have unique coordinates in these bases. -/
theorem recouples [Simple A] [Simple Y] [Simple (A ⊗ Y)] (D : CubeRanks A Y)
    {z a : ℂ} (B : S.diagram.Central z) (G : S.diagram.Golden a) :
    ∃ M : Coefficients, S.diagram.Recouples M ∧ M.a = a ∧ M.z = z := by
  let J := S.diagram
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have n₀ := identity_ne_zero (unit C) (id_nonzero _)
  have n₁ := identity_ne_zero U (id_nonzero _)
  have n₂ := identity_ne_zero V (id_nonzero _)
  have n₃ := identity_ne_zero UV (id_nonzero _)
  have cp : IsMap (unit C) UU J.cup.i := IsMap.basic _ _ S.fib.cup
  have fk : IsMap U UU J.fork.i := IsMap.basic _ _ S.fib.tr
  have ps : IsMap UV (prod V U) J.pass.hom := IsMap.basic _ _ S.pass.hom
  have u : IsMap (unit C) VV J.unit.i := IsMap.basic _ _ S.vacuum.i
  have v : IsMap V VV J.single.i := IsMap.basic _ _ S.single.i
  have w : IsMap UV VV J.mixed.i := IsMap.basic _ _ S.mixed.i
  have cu := ((cp.right V).rebracket (IsMap.unit_left_inv V)).retarget (IsMap.assoc U U V)
  have fo := (fk.right V).retarget (IsMap.assoc U U V)
  have wa := (w.left U).retarget (IsMap.assoc_inv U V V)
  have ua := ((u.left U).retarget (IsMap.assoc_inv U V V)).rebracket (IsMap.unit_right_inv U)
  have va := (v.left U).retarget (IsMap.assoc_inv U V V)
  have cr : IsMap (prod UV V) VVV J.cross :=
    (((ps.right V).retarget (IsMap.assoc V U V)).comp (w.left V)).retarget (IsMap.assoc_inv V V V)
  have vv := (v.left V).retarget (IsMap.assoc_inv V V V)
  obtain ⟨e,he⟩ := IsMap.line D.unit (u.comp (v.right V)) (J.nonzero_unit n₀) (u.comp vv)
  obtain ⟨h,hh⟩ := IsMap.line D.scalar (ua.comp (w.right V)) (J.nonzero_scalar n₁) (ua.comp cr)
  have l₀ : IsMap V VVV J.L₀ := (u.right V).rebracket (IsMap.unit_left_inv V)
  have l₁ : IsMap V VVV J.L₁ := v.comp (v.right V)
  have l₂ : IsMap V VVV J.L₂ := cu.comp (wa.comp (w.right V))
  have k₀ : IsMap UV VVV J.K₀ := w.comp (v.right V)
  have k₁ : IsMap UV VVV J.K₁ := va.comp (w.right V)
  have k₂ : IsMap UV VVV J.K₂ := fo.comp (wa.comp (w.right V))
  obtain ⟨b₀,b₁,b₂,hb⟩ := IsMap.three D.single l₀ l₁ l₂ (J.independentL n₂)
    (((u.left V).rebracket (IsMap.unit_right_inv V)).retarget (IsMap.assoc_inv V V V))
  obtain ⟨d₀,d₁,d₂,hd⟩ := IsMap.three D.single l₀ l₁ l₂ (J.independentL n₂) (v.comp vv)
  obtain ⟨f₀,f₁,f₂,hf⟩ := IsMap.three D.single l₀ l₁ l₂ (J.independentL n₂) (cu.comp (wa.comp cr))
  obtain ⟨g₀,g₁,g₂,hg⟩ := IsMap.three D.mixed k₀ k₁ k₂ (J.independentK n₃) (w.comp vv)
  obtain ⟨i₀,i₁,i₂,hi⟩ := IsMap.three D.mixed k₀ k₁ k₂ (J.independentK n₃) (va.comp cr)
  obtain ⟨j₀,j₁,j₂,hj⟩ := IsMap.three D.mixed k₀ k₁ k₂ (J.independentK n₃) (fo.comp (wa.comp cr))
  exact ⟨⟨a,z,e,h,b₀,b₁,b₂,d₀,d₁,d₂,f₀,f₁,f₂,g₀,g₁,g₂,i₀,i₁,i₂,j₀,j₁,j₂⟩,
    ⟨B,G,he,hh,hb,hd,hf,hg,hi,hj⟩,rfl,rfl⟩

end Splitting

end CatLib.RankFour.AdjointE8
