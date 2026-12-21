/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:34:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Monadic
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fusion
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # The adjunction for the left regular representation -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D]
open MonoidalCategory
variable [MonoidalCategory D] {U : D ⥤ C} {I : C ⥤ D ⥤ D}
    (q : U ⋙ I ≅ tensoringLeft D)

def atUnit : 𝟭 D ≅ U ⋙ I ⋙ (evaluation D D).obj (𝟙_ D) :=
  NatIso.ofComponents (fun X => (ρ_ X).symm ≪≫ (q.app X).symm.app (𝟙_ D)) (by
    intro X Y f
    change f ≫ (ρ_ Y).inv ≫ (q.inv.app Y).app (𝟙_ D) =
      ((ρ_ X).inv ≫ (q.inv.app X).app (𝟙_ D)) ≫ (I.map (U.map f)).app (𝟙_ D)
    have h := NatTrans.congr_app (q.inv.naturality f) (𝟙_ D)
    change f ▷ (𝟙_ D) ≫ (q.inv.app Y).app (𝟙_ D) =
      (q.inv.app X).app (𝟙_ D) ≫ (I.map (U.map f)).app (𝟙_ D) at h
    erw [rightUnitor_inv_naturality_assoc,h,assoc])

variable [MonoidalCategory C] {F : C ⥤ D} [U.Monoidal] (a : F ⊣ U)

include q in
/-- Theorem 7.7(a). Only the realization of U by left tensoring is needed. -/
theorem regular :
    letI := a.leftAdjointOplaxMonoidal
    (Monad.comparison a).IsEquivalence ∧ Nonempty (Monad.comparison a).Monoidal := by
  let := a.leftAdjointOplaxMonoidal
  exact ⟨monadic a (atUnit q),⟨comparisonMonoidal a⟩⟩

section
variable [F.OplaxMonoidal] [a.IsMonoidal]
local notation "K" => Monad.comparison a

theorem right [LeftRigidCategory D] : RightFusionInvertible a.toMonad := by
  intro X Y
  let M := (K).obj (F.obj X)
  let : HasLeftDual M := @HasLeftDual.mk _ _ _ M ((K).obj (ᘁ(F.obj X)))
    (mapExactPairing (K) (ᘁ(F.obj X)) (F.obj X))
  have := rightOperator_iso M Y
  exact a.toMonad.forget.map_isIso (rightOperator M Y)

theorem left [RightRigidCategory D] : LeftFusionInvertible a.toMonad := by
  intro X Y
  let M := (K).obj (F.obj Y)
  let : HasRightDual M := @HasRightDual.mk _ _ _ M ((K).obj ((F.obj Y)ᘁ))
    (mapExactPairing (K) (F.obj Y) ((F.obj Y)ᘁ))
  have := leftOperator_iso X M
  exact a.toMonad.forget.map_isIso (leftOperator X M)
end

/-- Theorem 7.7(c) holds for every strong monoidal right adjoint from a rigid category. -/
theorem hopf [RigidCategory D] :
    letI := a.leftAdjointOplaxMonoidal
    LeftFusionInvertible a.toMonad ∧ RightFusionInvertible a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  exact ⟨left a,right a⟩

end CatLib.Bimonad.Fibre
