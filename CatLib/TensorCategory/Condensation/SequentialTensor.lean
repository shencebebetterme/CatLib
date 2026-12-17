/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:03:06 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.Sequential
public import CatLib.TensorCategory.Condensation.ModuleTensorator
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # The tensor comparison for sequential condensation

The two-stage quotient `M ⊗ N ⟶ M ⊗_A N ⟶ M ⊗_B N` induces the
comparison on local modules. The local braidings are determined by their
values on the common ambient tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits RightModules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (B : CommMon (LocalModules A))
  [HasCoequalizers (LocalModules A)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "G" => flattenLocal A B
local notation "V" => Functor.obj (ambientAlgebra A) B
local notation "U" => forget (CommMon.X (V))
local instance relComm : IsCommMonObj B.X := B.comm
local instance ambComm : IsCommMonObj (V).X := (V).comm

/-- Both regular modules have the same ambient action, `U(μ_B) ∘ q = μ_{UB}`. -/
def flattenUnitIso : 𝟙_ (LocalModules (V).X) ≅ (G).obj (𝟙_ (LocalModules B.X)) :=
  (IsLocalModule _).isoMk (Monad.Algebra.isoMk (Iso.refl _) (by
    change 𝟙 _ ▷ _ ≫ _ = _ ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl))

/-- The map between the two relative tensor products induced by the ambient identity. -/
def flattenTensorator (M N : LocalModules B.X) :
    (G).obj M ⊗ (G).obj N ⟶ (G).obj (M ⊗ N) :=
  (IsLocalModule _).homMk (laxImageTensorator (forget A) B M.obj N.obj)

@[reassoc] theorem quotient_flattenTensorator (M N : LocalModules B.X) :
    μ (forget (V).X) ((G).obj M) ((G).obj N) ≫ (forget (V).X).map (flattenTensorator A B M N) =
      μ (forget B.X ⋙ forget A) M N := by
  change μ (forget (V).X) ((G).obj M) ((G).obj N) ≫ (forget (V).X).map (flattenTensorator A B M N) =
    μ (forget A) M.obj.A N.obj.A ≫ (forget A).map (μ (forget B.X) M N)
  rw [forget_tensorator (V).X, forget_tensorator B.X]
  exact quotient_laxImageTensorator (forget A) B M.obj N.obj

/-- The two-stage quotient makes flattening lax monoidal. Its unit comparison
is the identity of the regular ambient algebra. -/
instance flattenLaxMonoidal : (G).LaxMonoidal := by
  letI : ((G) ⋙ U).LaxMonoidal := inferInstanceAs ((forget B.X ⋙ forget A).LaxMonoidal)
  letI (X Y : LocalModules (V).X) : Epi (μ U X Y) := by rw [forget_tensorator]; infer_instance
  letI (X Y Z : LocalModules (V).X) : Epi (μ U X Y ▷ (U).obj Z) := by rw [forget_tensorator]; infer_instance
  apply laxMonoidalOfComposite (G) U (flattenUnitIso A B).hom (flattenTensorator A B)
  · change ε U ≫ 𝟙 _ = ε (forget B.X ⋙ forget A)
    rw [Category.comp_id]
    change ((MonObj.one (X := (V).X) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) =
      ε (forget A) ≫ (forget A).map (ε (forget B.X))
    change ((ε (forget A) ≫ (forget A).map (MonObj.one (X := B.X))) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ = _
    simp only [Category.comp_id]
    congr 2
    change _ = (MonObj.one (X := B.X) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _
    simp
  · exact quotient_flattenTensorator A B

/-- The lax comparison already intertwines the two local braidings. -/
instance flattenLaxBraided : (G).LaxBraided where
  braided M N := by
    let q := tensorQuotient ((G).obj M).obj ((G).obj N).obj
    apply (U).map_injective
    apply (cancel_epi q).mp
    change q ≫ (U).map (flattenTensorator A B M N ≫ (G).map (β_ M N).hom) =
      q ≫ (U).map ((β_ ((G).obj M) ((G).obj N)).hom ≫ flattenTensorator A B N M)
    have a := quotient_flattenTensorator A B M N
    have b := quotient_flattenTensorator A B N M
    rw [forget_tensorator (V).X] at a b
    dsimp only [q]
    erw [Functor.map_comp, ← Category.assoc, a, Functor.map_comp, quotient_braiding_assoc (V).X ((G).obj M) ((G).obj N), b]
    exact Functor.LaxBraided.braided (F := forget B.X ⋙ forget A) M N

end CatLib.LocalModules
