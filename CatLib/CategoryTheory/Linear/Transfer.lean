/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:05:21 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Transfer

/-! # Transport of linear hom spaces

A fully faithful additive functor identifies each hom group with a hom group
in its target. Pulling back the scalar action gives F(rf) = rF(f).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
variable (k : Type*) [Semiring k] {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive]
  (ff : F.FullyFaithful)

/-- Pull back the scalar action using f ↦ F(f) and its inverse on each hom group. -/
@[instance_reducible] def linearOfFullyFaithful : Linear k C where
  homModule X Y := by
    letI : SMul k (X ⟶ Y) := ⟨fun r f => ff.preimage (r • F.map f)⟩
    exact Function.Injective.module k (F.mapAddHom (X := X) (Y := Y))
      (fun _ _ eq => ff.map_injective eq) (fun _ _ => ff.map_preimage _)
  smul_comp _ _ _ r f g := by
    apply ff.map_injective
    change F.map (ff.preimage (r • F.map f) ≫ g) = F.map (ff.preimage (r • F.map (f ≫ g)))
    simp
  comp_smul _ _ _ f r g := by
    apply ff.map_injective
    change F.map (f ≫ ff.preimage (r • F.map g)) = F.map (ff.preimage (r • F.map (f ≫ g)))
    simp

/-- With the transported scalar action, F is k-linear on every hom space. -/
theorem linearFunctor_ofFullyFaithful :
    letI := linearOfFullyFaithful k F ff
    F.Linear k := by
  let := linearOfFullyFaithful k F ff
  exact ⟨fun _ _ => ff.map_preimage _⟩

end CatLib
