/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:29:10 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Generators.Extension

/-! # Comparison of a linear extension with the input on generators -/
@[expose] public section
noncomputable section
namespace CatLib.SumGenerators
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {ι M D : Type*} [Category* M] [Preadditive M] [Category* D] [Preadditive D]
    {J : ι → M} {X Y Z : M}

variable {k : Type*} [Field k] [Linear k M] [Linear k D]

namespace Data
variable {V : ι → D} (A : Data k J V) (h : Generates J) [HasFiniteBiproducts D]

def compare (i : ι) : (A.extension h).obj (J i) ≅ V i where
  hom := biproduct.desc (fun j => A.map _ _ ((piece h (J i)).j j))
  inv := biproduct.lift (fun j => A.map _ _ ((piece h (J i)).p j))
  hom_inv_id := by
    dsimp only [extension]
    ext b a
    rw [assoc,biproduct.lift_π,biproduct.ι_desc_assoc,← A.comp,id_comp]
    by_cases e : a = b
    · subst b
      simp [Resolution.retract,A.id,family]
    · simp [e,(piece h (J i)).orth a b e]
  inv_hom_id := by
    rw [biproduct.lift_desc]
    simpa only [id_comp,comp_id,A.id] using A.through h i i (𝟙 _) (𝟙 _)

@[reassoc] theorem natural (i j : ι) (f : J i ⟶ J j) :
    (A.extension h).map f ≫ (A.compare h j).hom =
      (A.compare h i).hom ≫ A.map i j f := by
  dsimp only [extension,compare]
  apply biproduct.hom_ext'
  intro a
  rw [biproduct.ι_matrix_assoc,biproduct.lift_desc,biproduct.ι_desc_assoc,← A.comp]
  simpa only [entry,assoc,comp_id] using A.through h _ _ ((piece h (J i)).j a ≫ f) (𝟙 _)

end Data
end CatLib.SumGenerators
