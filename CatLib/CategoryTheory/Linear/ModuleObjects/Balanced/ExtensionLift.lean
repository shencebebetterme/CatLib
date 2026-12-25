/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:09:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Extension
public import CatLib.CategoryTheory.Linear.ModuleObjects.Lift


/-! # Linear functors commute with extension to free modules
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- Comparison on free modules for any additive linear functor. -/
def freeIso (X : C) : free (F.obj X) ≅ (lift k K F).obj (free X) :=
  isoOfUnderlying ((p k K).mapIso F X) (fun a => by
    apply (p k K).hom_ext
    intro b
    change _ ≫ (p k K).left _ a ≫ ((p k K).mapIso F X).hom =
      _ ≫ ((p k K).mapIso F X).hom ≫ F.map ((p k K).left X a)
    rw [DualFamily.ι_left_assoc, DualFamily.ι_mapIso, DualFamily.ι_mapIso_assoc,
      ← F.map_comp, DualFamily.ι_left])

@[reassoc] theorem ι_freeIso (X : C) (a : K) :
    (p k K).ι (F.obj X) a ≫ hom (freeIso k K F X).hom = F.map ((p k K).ι X a) :=
  (p k K).ι_mapIso F X a

@[reassoc] theorem gen_freeIso (X : C) :
    gen k K (F.obj X) ≫ hom (freeIso k K F X).hom = F.map (gen k K X) :=
  ι_freeIso k K F X 1

@[reassoc] theorem freeIso_natural {X Y : C} (f : X ⟶ Y) :
    (extension k K D).map (F.map f) ≫ (freeIso k K F Y).hom =
      (freeIso k K F X).hom ≫ (lift k K F).map ((extension k K C).map f) := by
  apply free_ext
  rw [hom_comp, hom_comp, gen_map_assoc, gen_freeIso, gen_freeIso_assoc,
    lift_map, ← F.map_comp (gen k K X), gen_map, F.map_comp]

def freeComparison : F ⋙ extension k K D ≅ extension k K C ⋙ lift k K F :=
  NatIso.ofComponents (freeIso k K F) (fun f => freeIso_natural k K F f)

end CatLib.ModuleObjects.Balanced
