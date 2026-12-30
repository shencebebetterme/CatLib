/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:36:45 +08:00
-/
module

public import CatLib.TensorCategory.Deligne.Map
public import CatLib.LinearAlgebra.TensorMap

/-! # What can be detected on a product of functors?

A single nonzero object in the other source tests faithfulness.
For fullness, one image object must be nonzero. These assumptions
exclude a tensor product with a zero category.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k C] [Linear k D]
    (F : A ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

/-- The images of two singletons suffice to detect fullness. -/
theorem matrixMap_full_iff {X : A} {Y : B}
    (hx : 𝟙 (F.obj X) ≠ 0) (hy : 𝟙 (G.obj Y) ≠ 0) :
    (matrixMap k F G).Full ↔ F.Full ∧ G.Full := by
  rw [matrixMap, AdditiveEnvelope.map_full_iff]
  refine ⟨fun h => ?_, fun ⟨_,_⟩ => inferInstance⟩
  let L := LinearTensorProduct.map k F G
  have surj (U V : LinearTensorProduct k A B) :
      Function.Surjective (TensorProduct.map
        (F.mapLinearMap k (X := U.left) (Y := V.left))
        (G.mapLinearMap k (X := U.right) (Y := V.right))) :=
    L.map_surjective (X := U) (Y := V)
  refine ⟨⟨fun {U V} f => ?_⟩, ⟨fun {U V} g => ?_⟩⟩
  · obtain ⟨x,h⟩ := surj ⟨U,Y⟩ ⟨V,Y⟩ (f ⊗ₜ[k] 𝟙 (G.obj Y))
    exact left_mem_range_of_tmul
      (f := F.mapLinearMap k (X := U) (Y := V)) (g := G.mapLinearMap k (X := Y) (Y := Y))
      (w := f) (z := 𝟙 (G.obj Y)) ⟨x,h⟩ hy
  · obtain ⟨x,h⟩ := surj ⟨X,U⟩ ⟨X,V⟩ (𝟙 (F.obj X) ⊗ₜ[k] g)
    exact right_mem_range_of_tmul
      (f := F.mapLinearMap k (X := X) (Y := X)) (g := G.mapLinearMap k (X := U) (Y := V))
      (w := 𝟙 (F.obj X)) (z := g) ⟨x,h⟩ hx

/-- Faithfulness can be read off on either side as long as one object
of the opposite source is nonzero. -/
theorem matrixMap_faithful_iff {X : A} {Y : B} (hx : 𝟙 X ≠ 0) (hy : 𝟙 Y ≠ 0) :
    (matrixMap k F G).Faithful ↔ F.Faithful ∧ G.Faithful := by
  rw [matrixMap, AdditiveEnvelope.map_faithful_iff]
  refine ⟨fun h => ?_, fun ⟨_,_⟩ => inferInstance⟩
  let L := LinearTensorProduct.map k F G
  have inj (P Q : LinearTensorProduct k A B) :=
    (injective_iff_map_eq_zero (L.mapLinearMap k (X := P) (Y := Q))).mp L.map_injective
  constructor
  · constructor
    intro U V
    apply (injective_iff_map_eq_zero (F.mapLinearMap k (X := U) (Y := V))).mpr
    intro f hf
    refine ((tmul_eq_zero_iff (k := k) f (𝟙 Y)).mp (inj ⟨U,Y⟩ ⟨V,Y⟩ _ ?_)).resolve_right hy
    change F.map f ⊗ₜ[k] G.map (𝟙 Y) = 0
    rw [show F.map f = 0 from hf,TensorProduct.zero_tmul]
  · constructor
    intro U V
    apply (injective_iff_map_eq_zero (G.mapLinearMap k (X := U) (Y := V))).mpr
    intro g hg
    refine ((tmul_eq_zero_iff (k := k) (𝟙 X) g).mp (inj ⟨X,U⟩ ⟨X,V⟩ _ ?_)).resolve_left hx
    change F.map (𝟙 X) ⊗ₜ[k] G.map g = 0
    rw [show G.map g = 0 from hg,TensorProduct.tmul_zero]

end CatLib.DeligneTensorProduct
