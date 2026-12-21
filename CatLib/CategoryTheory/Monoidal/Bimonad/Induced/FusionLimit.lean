/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:52:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.UnitLimit
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Middle
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Preservation

/-! # From a unit equalizer to the middle equalizer via the Hopf operator -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a

@[reassoc] theorem left_natural (X : C) {M N : D} (f : M ⟶ N) :
    F.map (X ◁ U.map f) ≫ Adjunction.left a X N =
      Adjunction.left a X M ≫ F.obj X ◁ f := by
  rw [Adjunction.left,Adjunction.left,← δ_natural_right_assoc,← whiskerLeft_comp,
    a.counit_naturality,whiskerLeft_comp,assoc]

@[reassoc] theorem left_unit (X Y : C) :
    F.map (X ◁ a.unit.app Y) ≫ Adjunction.left a X (F.obj Y) = δ F X Y := by
  erw [Adjunction.left,← δ_natural_right_assoc,← whiskerLeft_comp,
    a.left_triangle_components,whiskerLeft_id,comp_id]
  rfl

theorem middle_limit (hopf : ∀ X M, IsIso (Adjunction.left a X M))
    (p : PreservesCoreflexive F) (lft : ∀ X, PreservesCoreflexive (tensorLeft (C := C) X))
    (h : UnitLimit a.toMonad) : MiddleLimit F := by
  intro X Y
  let T := a.toMonad
  have := unit_pair T Y
  have := lft X (T.η.app (T.obj Y)) (T.map (T.η.app Y))
  have := map_coreflexive (tensorLeft X) (T.η.app (T.obj Y)) (T.map (T.η.app Y))
  have := p ((tensorLeft X).map (T.η.app (T.obj Y))) ((tensorLeft X).map (T.map (T.η.app Y)))
  let L := isLimitForkMapOfIsLimit (tensorLeft X) _ (h Y).some
  let R := isLimitForkMapOfIsLimit F _ L
  have := u_iso a (hopf (𝟙_ C))
  refine ⟨Fork.isLimitEquivOfIsos _ _ (asIso (Adjunction.left a X (F.obj Y)))
    (asIso (Adjunction.left a X (F.obj (U.obj (F.obj Y))) ≫ F.obj X ◁ u a (F.obj Y)))
    (Iso.refl (F.obj (X ⊗ Y))) ?_ ?_ ?_ R⟩
  · change Adjunction.left a X (F.obj Y) ≫ step F X (F.obj Y) =
      F.map (X ◁ a.unit.app (U.obj (F.obj Y))) ≫ Adjunction.left a X _ ≫ _
    erw [left_step,left_unit_assoc a X (U.obj (F.obj Y))]
  · change Adjunction.left a X (F.obj Y) ≫ F.obj X ◁ l F Y =
      F.map (X ◁ U.map (F.map (a.unit.app Y))) ≫ Adjunction.left a X _ ≫ _
    rw [left_natural_assoc,← whiskerLeft_comp,u_free]
    rfl
  · exact (id_comp _).trans (left_unit a X Y).symm

variable (T : Monad C) [IsBimonad T]

omit [MonoidalCategory C] [IsBimonad T] in
theorem preserves_free (p : PreservesCoreflexive T.toFunctor) :
    PreservesCoreflexive T.free := by
  intro A B f g _
  have : PreservesLimit (parallelPair f g) (T.free ⋙ T.forget) := p f g
  exact preservesLimit_of_reflects_of_preserves T.free T.forget

/-- Lemma 6.16. -/
theorem middle_of_fusion (hopf : LeftFusionInvertible T)
    (p : PreservesCoreflexive T.toFunctor)
    (lft : ∀ X, PreservesCoreflexive (tensorLeft (C := C) X))
    (h : UnitLimit T) : MiddleLimit T.toFunctor := by
  have hl : ∀ X M, IsIso (Adjunction.left T.adj X M) :=
    fun X => (Adjunction.left_iff T X).mp (hopf X)
  have t : ∀ X, T.adj.toMonad.η.app X = T.η.app X := fun _ => comp_id _
  have R := middle_limit T.adj hl (preserves_free T p) lft (fun X =>
    ⟨changeFork (h X).some (t X) (t (T.obj X)) (congrArg T.map (t X))⟩)
  intro X Y
  exact ⟨isLimitForkMapOfIsLimit T.forget _ (R X Y).some⟩

end CatLib.Bimonad.Induced
