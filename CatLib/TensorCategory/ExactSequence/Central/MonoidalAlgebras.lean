/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:54:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Free
public import CatLib.TensorCategory.ExactSequence.Central.MonoidalKleisli

/-! # Projection formulas for the monoidal algebra adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section
variable {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]

theorem left_eq (X : C) (V : D) :
    projLeft a X V = (a.unit.app X ▷ R.obj V) ≫ μ R (F.obj X) V := by
  rw [projLeft,Adjunction.homEquiv_unit,R.map_comp,Adjunction.unit_app_tensor_comp_map_δ_assoc,
    ← μ_natural_right,tensorHom_comp_whiskerLeft_assoc,a.right_triangle_components,tensorHom_id]

theorem right_eq (V : D) (X : C) :
    projRight a V X = (R.obj V ◁ a.unit.app X) ≫ μ R V (F.obj X) := by
  rw [projRight,Adjunction.homEquiv_unit,R.map_comp,Adjunction.unit_app_tensor_comp_map_δ_assoc,
    ← μ_natural_left,tensorHom_comp_whiskerRight_assoc,a.right_triangle_components,id_tensorHom]
  rfl

attribute [local instance] MonoidalKleisli.ofAdjunction

theorem strength [ProjectionFormula a] : InvertibleStrength a.toMonad where
  left X Y := by
    change IsIso ((a.unit.app X ▷ R.obj (F.obj Y)) ≫ μ (F ⋙ R) X Y)
    rw [comp_μ,← assoc,← left_eq]
    infer_instance
  right X Y := by
    change IsIso ((R.obj (F.obj X) ◁ a.unit.app Y) ≫ μ (F ⋙ R) X Y)
    rw [comp_μ,← assoc,← right_eq]
    infer_instance

end

variable (T : Monad C) [IsMonoidalMonad T]
variable [InvertibleStrength T]
attribute [local instance] InvertibleStrength.left InvertibleStrength.right

/-- As an endofunctor the monad tensors on the right by its value at the unit. -/
def tensorIso : tensorRight (T.obj (𝟙_ C)) ≅ T.toFunctor :=
  NatIso.ofComponents (fun X => asIso ((T.η.app X ▷ T.obj (𝟙_ C)) ≫ μ T.toFunctor X (𝟙_ C)) ≪≫
      T.toFunctor.mapIso (ρ_ X)) fun {X Y} f => by
    change (f ▷ T.obj (𝟙_ C)) ≫ ((_ ≫ _) ≫ T.map (ρ_ Y).hom) = (_ ≫ T.map (ρ_ X).hom) ≫ T.map f
    erw [assoc,← comp_whiskerRight_assoc,T.η.naturality f,comp_whiskerRight_assoc,
      μ_natural_left_assoc,← T.map_comp,rightUnitor_naturality,T.map_comp,assoc,assoc]

variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right

theorem exact_monad : Monad.PreservesColimitOfIsReflexivePair T.toFunctor where
  out _ _ f g _ := preservesColimit_of_natIso (parallelPair f g) (tensorIso T)

variable [HasReflexiveCoequalizers C]
attribute [local instance] exact_monad monoidal free forget adjunction

theorem projection : ProjectionFormula T.adj where
  left X A := by
    rw [left_eq,Monad.adj_unit]
    exact left_iso X A
  right A X := by
    rw [right_eq,Monad.adj_unit]
    exact right_iso X A

end CatLib.MonoidalEM
