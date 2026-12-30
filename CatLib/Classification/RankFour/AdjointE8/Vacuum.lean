/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:54:43 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Triple
public import CatLib.TensorCategory.Pivotal.VacuumCoefficient
public import CatLib.FusionCategory.Center.PivotalDimensionSquare

/-! # The numerical vacuum constraint for YYY -/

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

namespace Diagram

variable {M : Coefficients}

theorem Triple.vacuum {F G : C ⥤ C} [G.Additive] {J : Diagram F G}
    (T : J.Triple M) :
    G ◁ₜ J.unit.i ≫ J.unit.r ▷ₜ G = M.b00 • 𝟙 G := by
  have t := congrArg (fun f => f ≫ J.unit.r ▷ₜ G) T.b0
  simp [L₀,L₁,L₂,Preadditive.add_comp,Linear.smul_comp,
    ← Functor.whiskerRight_comp,single_unit,mixed_unit] at t
  exact t

end Diagram

namespace Splitting
open FusionCenter
variable (S : Splitting A Y) {M : Coefficients}

theorem vacuum_entry (H : S.diagram.Triple M) :
    (ρ_ Y).inv ≫ Y ◁ S.vacuum.i ≫ (α_ Y Y Y).inv ≫ S.vacuum.r ▷ Y ≫ (λ_ Y).hom =
    M.b00 • 𝟙 Y := by
  let u := atom Y
  let v := prod u u
  apply TensorRightComparison.injective u u
  rw [← compose _ (prod u (unit C)), ← compose _ (prod u v), ← compose _ (prod v u),
    ← compose _ (prod (unit C) u), right_unit_inv,← left,association_inv,← right,
    left_unit,smul,identity]
  simp only [Category.id_comp,Category.comp_id]
  exact H.vacuum

theorem square_loop [Simple Y] (q : ExactPairing Y Y)
    (H : S.diagram.Triple M) (p : PivotalStructure C) :
    (M.b00 * pivotalDimension ℂ p Y)^2 = 1 := by
  have eq := pairingTrace_mul_vacuum q S.vacuum (S.vacuum_entry H)
  have norm := pairingNorm_eq ℂ q q (p.iso.app Y)
  have dim : pivotalDimension ℂ p Y = pivotalDimension ℂ p (Yᘁ : C) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (pivotalDimension_iso p (rightDualIso q (HasRightDual.exact (X := Y))))
  rw [pairingNorm,squaredNorm_pivotal,← dim] at norm
  rw [mul_comm,mul_pow,sq (pivotalDimension ℂ p Y),← norm,← sq,← mul_pow,eq,one_pow]

end Splitting

end CatLib.RankFour.AdjointE8
