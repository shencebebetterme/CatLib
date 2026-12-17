/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:35:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralProductSquares

/-!
# Intertwiners of central translations

A natural transformation `u : F ⟶ F'` intertwines two translation
comparisons if `χ_Z(m) ≫ m ◁ u_Z = χ'_Z(m)`. This property is preserved
by contraction of crossings along a balanced bifunctor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C D E M N P : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {F F' : Center C ⥤ Center D} [F.Monoidal] [F'.Monoidal]
    {G G' : Center D ⥤ Center E} [G.Monoidal] [G'.Monoidal]

namespace CentralTranslationComparison

/-- Changing the transported label by `u_Z` identifies the two crossings. -/
def Intertwines (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (e' : CentralTranslationComparison M (F' ⋙ CenterOpposite.functor D)) (u : F ⟶ F') : Prop :=
  ∀ Z m, (e.iso Z m).hom ≫ m ⊴ᵣ (u.app Z).f = (e'.iso Z m).hom

theorem intertwines_id (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D)) :
    e.Intertwines e (𝟙 F) := by
  intro Z m
  change (e.iso Z m).hom ≫ m ⊴ᵣ 𝟙 _ = _
  erw [actionHomRight_id, Category.comp_id]

theorem Intertwines.comp {H : Center C ⥤ Center D} [H.Monoidal]
    {e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D)}
    {e' : CentralTranslationComparison M (F' ⋙ CenterOpposite.functor D)}
    {e'' : CentralTranslationComparison M (H ⋙ CenterOpposite.functor D)}
    {u : F ⟶ F'} {v : F' ⟶ H} (h : e.Intertwines e' u) (j : e'.Intertwines e'' v) :
    e.Intertwines e'' (u ≫ v) := by
  intro Z m
  rw [NatTrans.comp_app, Center.comp_f, actionHomRight_comp, ← Category.assoc, h, j]

end CentralTranslationComparison

namespace BalancedBifunctor.OuterActions

variable {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    {e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D)}
    {e' : CentralTranslationComparison M (F' ⋙ CenterOpposite.functor D)}
    {d : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E)}
    {d' : CentralTranslationComparison N (G' ⋙ CenterOpposite.functor E)}

/-- Intertwiners on either leg give the horizontal composite
`G(u_Z) ≫ v_(F'(Z))` on the balanced tensors. -/
theorem centralIso_intertwines {u : F ⟶ F'} {v : G ⟶ G'}
    (hu : e.Intertwines e' u) (hv : d.Intertwines d' v) (Z : Center C) (m : M) (n : N) :
    (A.centralIso e d Z m n).hom ≫
      B.toFunctor.obj (m,n) ⊴ᵣ (G.map (u.app Z) ≫ v.app (F'.obj Z)).f =
        (A.centralIso e' d' Z m n).hom := by
  let := A.rightLinear m
  let a := G.map (u.app Z) ≫ v.app (F'.obj Z)
  have r : B.toFunctor.obj (m,n) ⊴ᵣ a.f ≫ (A.rightIso m n (G'.obj (F'.obj Z)).1).hom =
      (A.rightIso m n (G.obj (F.obj Z)).1).hom ≫ (B.second m).map (n ⊴ᵣ a.f) :=
    μᵣ_naturality_right (B.second m) n a.f
  have s : (u.app Z).f ⊵ₗ n ≫ (d'.iso (F'.obj Z) n).hom =
      (d.iso (F.obj Z) n).hom ≫ n ⊴ᵣ a.f := by
    dsimp only [a]
    rw [Center.comp_f, actionHomRight_comp, ← Category.assoc, ← hv, ← Category.assoc]
    exact congrArg (· ≫ n ⊴ᵣ (v.app (F'.obj Z)).f) (d.naturality_center (u.app Z) n)
  apply (cancel_mono (A.rightIso m n (G'.obj (F'.obj Z)).1).hom).mp
  rw [Category.assoc, r, centralIso_right_assoc, contract_second, centralIso_right, ← hu]
  exact congrArg ((A.leftIso Z.1 m n).hom ≫ ·)
    ((B.contract_dinatural (u.app Z).f (e.iso Z m).hom (d'.iso (F'.obj Z) n).hom).trans
      (congrArg (B.contract _ (e.iso Z m).hom) s)).symm

end BalancedBifunctor.OuterActions
end CatLib
