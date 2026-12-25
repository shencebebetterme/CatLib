/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:19:52 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Naturality


/-! # Restriction to free objects is fully faithful for right exact scalar-linear functors
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]

variable {H G : ModuleObjects k K C ⥤ ModuleObjects k K D}
  [H.Additive] [G.Additive] [PreservesScalars H] [PreservesScalars G]
  (t : extension k K C ⋙ H ⟶ extension k K C ⋙ G) [PreservesFiniteColimits H]

def component (X : ModuleObjects k K C) : H.obj X ⟶ G.obj X :=
  Cofork.IsColimit.desc (image X H) _ (coequalizes t X)

@[reassoc] theorem π_component (X : ModuleObjects k K C) :
    H.map (π X) ≫ component t X = t.app X.obj ≫ G.map (π X) :=
  Cofork.IsColimit.π_desc' (image X H) _ (coequalizes t X)

/-- Descent of a natural transformation via the canonical free presentation. -/
def descend : H ⟶ G where
  app := component t
  naturality X Y f := by
    apply (cancel_epi (H.map (π X))).mp
    rw [π_component_assoc, ← H.map_comp_assoc, ← natural, H.map_comp, assoc, π_component]
    erw [all_maps_assoc, ← G.map_comp, natural, G.map_comp]

@[simp] theorem descend_free (X : C) : (descend t).app (free X) = t.app X := by
  apply (cancel_epi (H.map (π (free X)))).mp
  exact (π_component t (free X)).trans (all_maps t (π (free X))).symm

open CategoryTheory.Functor

/-- No exactness is required of the functor on the right. -/
theorem restriction_bijective (H G : ModuleObjects k K C ⥤ ModuleObjects k K D)
    [H.Additive] [G.Additive] [PreservesScalars H] [PreservesScalars G]
    [PreservesFiniteColimits H] :
    Function.Bijective (fun s : H ⟶ G => whiskerLeft (extension k K C) s) := by
  constructor
  · intro a b h
    apply NatTrans.ext
    funext X
    apply (cancel_epi (H.map (π X))).mp
    have e : a.app (free X.obj) = b.app (free X.obj) :=
      congrArg (fun s : extension k K C ⋙ H ⟶ extension k K C ⋙ G => s.app X.obj) h
    rw [a.naturality, b.naturality, e]
  · intro s
    exact ⟨descend s, NatTrans.ext (funext fun X => descend_free s X)⟩

end CatLib.ModuleObjects.Density
