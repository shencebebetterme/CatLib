/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:13:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.FullyFaithful
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory


/-! # Filtered colimits of left exact linear presheaves

The colimit can be computed on modules at each object. Each element
has a representative at a single stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {C D : Type u} [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

variable {k} {J : Type u} [SmallCategory J] [IsFiltered J]
  (G : J ⥤ Dᵒᵖ ⥤ ModuleCat.{u} k)

omit [Preadditive D] [Linear k D] in
theorem filtered_exact (h : ∀ j, PreservesFiniteLimits (G.obj j)) :
    PreservesFiniteLimits (colimit G) := by
  have : PreservesFiniteLimits G.flip := by
    refine ⟨fun K _ _ => preservesLimitsOfShape_of_evaluation _ _ fun j => ?_⟩
    exact inferInstanceAs (PreservesLimitsOfShape K (G.obj j))
  have : PreservesFiniteLimits (G.flip ⋙ colim) := by infer_instance
  exact preservesFiniteLimits_of_natIso (colimitIsoFlipCompColim G).symm

omit [IsFiltered J] in
theorem colimit_linear (h : ∀ j, (G.obj j).Linear k) : (colimit G).Linear k where
  map_smul {X Y} f r := by
    apply (isColimitOfPreserves ((evaluation _ _).obj X) (colimit.isColimit G)).hom_ext
    intro j
    change (colimit.ι G j).app X ≫ (colimit G).map (r • f) =
      (colimit.ι G j).app X ≫ (r • (colimit G).map f)
    rw [← (colimit.ι G j).naturality, (G.obj j).map_smul, Linear.smul_comp,
      Linear.comp_smul, (colimit.ι G j).naturality]

def filtered (h : ∀ j, leftExact k D _ (G.obj j)) : Lex k D :=
  ⟨colimit G,filtered_exact G (fun j => (h j).1),colimit_linear G (fun j => (h j).2)⟩

omit [Preadditive D] [Linear k D] in
theorem exists_rep (X : Dᵒᵖ) (x : (colimit G).obj X) :
    ∃ j, ∃ y : (G.obj j).obj X, (colimit.ι G j).app X y = x :=
  Concrete.isColimit_exists_rep (G ⋙ (evaluation _ _).obj X)
    (isColimitOfPreserves ((evaluation _ _).obj X) (colimit.isColimit G)) x

end CatLib.Kelly
