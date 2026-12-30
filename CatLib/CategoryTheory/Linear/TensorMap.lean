/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:05:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BilinearLift
public import CatLib.CategoryTheory.Linear.TensorLift
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Functoriality of the linear tensor product

Extending the exterior product of two linear functors gives their action
on the linear tensor product. Tensor and braiding constraints are inherited
from the extension, and equivalences are detected on pure pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Prod TensorProduct
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false

namespace DeligneTensorProduct

/-- Braiding preservation for a componentwise functor. -/
@[instance_reducible] def prodBraided {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory A] [BraidedCategory B]
    [BraidedCategory C] [BraidedCategory D] (F : A ⥤ C) (G : B ⥤ D)
    [F.Braided] [G.Braided] : (F.prod G).Braided where
  braided X Y := by
    apply Prod.ext
    · exact Functor.LaxBraided.braided (F := F) X.1 Y.1
    · exact Functor.LaxBraided.braided (F := G) X.2 Y.2

end DeligneTensorProduct

namespace LinearTensorProduct
variable (R : Type*) [CommRing R] {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [Linear R A] [Linear R B] [Linear R C] [Linear R D]
    (F : A ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive] [F.Linear R] [G.Linear R]

instance [F.Full] [G.Full] : (map R F G).Full where
  map_surjective {X Y} :=
    TensorProduct.map_surjective
      (g := F.mapLinearMap R (X := X.left) (Y := Y.left)) F.map_surjective
      (g' := G.mapLinearMap R (X := X.right) (Y := Y.right)) G.map_surjective

/-- In particular, faithful linear functors over a field give a faithful
functor on the tensor product. For rings only two families of Hom modules
are required to be flat. -/
instance (priority := low) faithfulMapOfFlat [F.Faithful] [G.Faithful]
    [∀ X Y : C, Module.Flat R (X ⟶ Y)] [∀ X Y : B, Module.Flat R (X ⟶ Y)] :
    (map R F G).Faithful where
  map_injective {X Y} := TensorProduct.map_injective_of_flat_flat
    (F.mapLinearMap R (X := X.left) (Y := Y.left))
    (G.mapLinearMap R (X := X.right) (Y := Y.right)) F.map_injective G.map_injective

instance [F.Full] [F.Faithful] [G.Full] [G.Faithful] : (map R F G).Faithful :=
  (fullyFaithfulMap R F G (Functor.FullyFaithful.ofFullyFaithful F)
    (Functor.FullyFaithful.ofFullyFaithful G)).faithful

instance [F.EssSurj] [G.EssSurj] : (map R F G).EssSurj where
  mem_essImage p := ⟨⟨F.objPreimage p.left,G.objPreimage p.right⟩,
    ⟨pureIso (F.objObjPreimageIso _) (G.objObjPreimageIso _)⟩⟩

instance [F.IsEquivalence] [G.IsEquivalence] : (map R F G).IsEquivalence where

/-- Apply the functors to the two variables before taking a pure pair. -/
theorem isBilinear_map : IsBilinear (F.prod G ⋙ exterior R C D) R :=
  IsBilinear.iff_tmul.mpr fun _ _ _ _ =>
    ⟨TensorProduct.map (F.mapLinearMap R) (G.mapLinearMap R), fun _ _ => rfl⟩

/-- The entrywise functor agrees with the linear extension on pure pairs. -/
def liftMapIso : (isBilinear_map R F G).lift ≅ map R F G :=
  NatIso.ofComponents (fun X => Iso.refl ((map R F G).obj X)) fun {X Y} f => by
    change (isBilinear_map R F G).lift.map f ≫ 𝟙 _ =
      𝟙 ((map R F G).obj X) ≫ (map R F G).map f
    rw [Category.comp_id,Category.id_comp]
    induction f using TensorProduct.inductionOn with
    | tmul a b => exact (isBilinear_map R F G).lift_tmul (X := X) (Y := Y) a b
    | add f g hf hg => rw [Functor.map_add,Functor.map_add,hf,hg]

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive A] [MonoidalPreadditive B]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear R A] [MonoidalLinear R B] [MonoidalLinear R C] [MonoidalLinear R D]

instance [F.Monoidal] [G.Monoidal] : (map R F G).Monoidal := by
  let : (isBilinear_map R F G).lift.Monoidal := by unfold IsBilinear.lift; infer_instance
  exact Functor.Monoidal.transport (liftMapIso R F G)

instance [BraidedCategory A] [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]
    [F.Braided] [G.Braided] : (map R F G).Braided := by
  let := DeligneTensorProduct.prodBraided F G
  let : (isBilinear_map R F G).lift.Braided := by unfold IsBilinear.lift; infer_instance
  let h : (liftMapIso R F G).hom.IsMonoidal :=
    Functor.Monoidal.natTransIsMonoidal_of_transport (liftMapIso R F G)
  exact { (inferInstance : (map R F G).Monoidal),
    Functor.LaxBraided.ofNatIso (liftMapIso R F G) with }

/-- The functor on linear tensor products acts componentwise on pure pairs. -/
def exteriorMapIso :
    exterior R A B ⋙ map R F G ≅ F.prod G ⋙ exterior R C D :=
  Iso.refl _

open Functor.LaxMonoidal

instance [F.Monoidal] [G.Monoidal] : (exteriorMapIso R F G).hom.IsMonoidal where
  unit := by
    change ε (exterior R A B ⋙ map R F G) ≫ 𝟙 _ = ε (F.prod G ⋙ exterior R C D)
    rw [Category.comp_id,comp_ε]
    change (ε (F.prod G ⋙ exterior R C D) ≫ 𝟙 _) ≫ (map R F G).map (𝟙 (𝟙_ (LinearTensorProduct R A B))) = _
    erw [(map R F G).map_id,Category.comp_id,Category.comp_id]
  tensor X Y := by
    change μ (exterior R A B ⋙ map R F G) X Y ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (F.prod G ⋙ exterior R C D) X Y
    rw [Category.comp_id,id_tensorHom_id,Category.id_comp,comp_μ]
    change ((𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (F.prod G ⋙ exterior R C D) X Y ≫ 𝟙 _) ≫
      (map R F G).map (𝟙 ((exterior R A B).obj (X ⊗ Y))) = _
    erw [(map R F G).map_id,Category.comp_id,id_tensorHom_id,Category.id_comp,Category.comp_id]

end LinearTensorProduct
end CatLib
