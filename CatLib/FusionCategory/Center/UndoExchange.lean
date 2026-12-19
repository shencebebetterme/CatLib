/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:25:14 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionSymmetry

/-! # Undoing the exchange on both sides of a center symmetry -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open MonoidallyIsomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*} [Category* X] [Category* Y] [MonoidalCategory X]
    [MonoidalCategory Y] [BraidedCategory X] [BraidedCategory Y]

/-- The adjoint tensor structure on the inverse also reverses the braiding. -/
theorem inverse_reverses (e : X ≌ Y) [e.functor.Monoidal]
    (w : ∀ Z W, μ e.functor Z W ≫ e.functor.map (β_ W Z).inv =
      (β_ (e.functor.obj Z) (e.functor.obj W)).hom ≫ μ e.functor W Z) :
    letI := e.inverseMonoidal
    ∀ Z W, μ e.inverse Z W ≫ e.inverse.map (β_ Z W).hom =
      (β_ (e.inverse.obj W) (e.inverse.obj Z)).inv ≫ μ e.inverse W Z := by
  let := reverseBraiding X
  let : e.functor.Braided := { braided := w }
  let := e.inverseMonoidal
  let := inverseBraided e
  exact fun Z W => Functor.LaxBraided.braided (F := e.inverse) Z W

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
local notation "A" => exchange C

/-- Solve the two-sided exchange equation. The two inverse exchanges
are used separately, so there is no need to identify exchange squared
with the identity. -/
theorem undo_exchange (H : LinearBraidedEquivalence k (Center C) (Center C)) :
    ∃ E : LinearBraidedEquivalence k (Center C) (Center C),
      MonoidallyIsomorphic (((A) ⋙ E.equiv.functor) ⋙ A) H.equiv.functor := by
  let e := (A).asEquivalence
  let : e.functor.Monoidal := (inferInstance : (A).Monoidal)
  let : e.functor.Additive := (inferInstance : (A).Additive)
  let : e.functor.Linear k := (inferInstance : ((A).Linear k))
  let := e.inverseMonoidal
  have r := inverse_reverses e exchange_reverses
  have q : ∀ Z W, μ (H.equiv.functor ⋙ e.inverse) Z W ≫
      (H.equiv.functor ⋙ e.inverse).map (β_ Z W).hom =
      (β_ (e.inverse.obj (H.equiv.functor.obj W))
        (e.inverse.obj (H.equiv.functor.obj Z))).inv ≫ μ (H.equiv.functor ⋙ e.inverse) W Z := by
    intro Z W
    simp only [comp_μ,Functor.comp_map,Category.assoc]
    rw [← Functor.map_comp,Functor.LaxBraided.braided,Functor.map_comp,← Category.assoc,r,Category.assoc]
  let F := H.equiv.functor ⋙ e.inverse
  let b := compose_reversing F e.inverse r q
  let E : LinearBraidedEquivalence k (Center C) (Center C) := {
    equiv := (e.inverse ⋙ F).asEquivalence
    braided := b
    additive := (inferInstance : (e.inverse ⋙ F).Additive)
    linear := (inferInstance : ((e.inverse ⋙ F).Linear k)) }
  have l : MonoidallyIsomorphic (𝟭 _ ⋙ F) F :=
    ⟨F.leftUnitor,(inferInstance : (NatTrans.IsMonoidal F.leftUnitor.hom))⟩
  let : E.equiv.functor.Monoidal := E.braided.toMonoidal
  have f : MonoidallyIsomorphic ((A) ⋙ E.equiv.functor) F :=
    (assoc e.functor e.inverse F).symm.trans (((unit e).symm.whiskerRight F).trans l)
  exact ⟨E,(f.whiskerRight (A)).trans <| (assoc _ _ _).trans <|
    ((counit e).whiskerLeft _).trans (rightUnitor _)⟩

end CatLib.FusionCenter
