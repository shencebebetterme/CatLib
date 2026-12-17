/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:00:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedFrame
public import CatLib.FusionCategory.Grading.HomogeneousEnvelope
public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives

/-! # Reconstructing a crossed product in tensor coordinates

Compute the tensor product on pairs first. Tensor representatives then
give the associator and its pentagon by fully faithful transport.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)

def value (X : G × γ.Component 1) : C := X.2.obj ⊗ P.X X.1

abbrev Coordinates := InducedCategory C P.value

abbrev eval : P.Coordinates ⥤ C := inducedFunctor P.value

theorem support (X : P.Coordinates) : γ.component k C X.1 (P.eval.obj X) := by
  change γ.component k C X.1 (X.2.obj ⊗ (P.line X.1).obj)
  simpa only [one_mul] using γ.tensor_support X.2.property (P.line X.1).property

def coordinate {g : G} (X : γ.Component g) : P.Coordinates :=
  (g,(P.chart g).toFunctor.asEquivalence.inverse.obj X)

def evaluationIso {g : G} (X : γ.Component g) : P.eval.obj (P.coordinate X) ≅ X.obj :=
  (γ.component k C g).ι.mapIso ((P.chart g).toFunctor.asEquivalence.counitIso.app X)

def lifts : TensorRepresentatives P.eval where
  tensor X Y := (X.1 * Y.1, P.product X.1 Y.1 X.2 Y.2)
  unit := P.coordinate (g := 1) ⟨𝟙_ C,(γ.component k C 1).prop_unit⟩
  tensorIso X Y := (P.tensorIso X.1 Y.1 X.2 Y.2).symm
  unitIso := (P.evaluationIso (g := 1) ⟨𝟙_ C,(γ.component k C 1).prop_unit⟩).symm

instance : MonoidalCategory P.Coordinates := P.lifts.monoidal
instance : P.eval.Monoidal := P.lifts.functorMonoidal
instance : P.eval.Additive where map_add := rfl
instance : P.eval.Linear k where map_smul _ _ := rfl
instance : MonoidalPreadditive P.Coordinates := monoidalPreadditive_of_faithful P.eval
instance : MonoidalLinear k P.Coordinates := MonoidalLinear.ofFaithful k P.eval

def pair (g : G) (V : D) : P.Coordinates := (g,V)

theorem coordinate_product (g h : G) (V W : D) :
    P.pair g V ⊗ P.pair h W =
      P.pair (g*h) ((V ⊗ (P.twist g).obj W) ⊗ P.factor g h) := rfl

def arrow (g : G) {V W : D} (f : V ⟶ W) :
    P.pair g V ⟶ P.pair g W :=
  InducedCategory.homMk (f.hom ▷ P.X g)

theorem coordinate_tensorHom (g h : G) {V V' W W' : D} (f : V ⟶ V') (u : W ⟶ W') :
    P.arrow g f ⊗ₘ P.arrow h u =
      P.arrow (g*h) ((f ⊗ₘ (P.twist g).map u) ▷ P.factor g h) := by
  apply P.eval.map_injective
  rw [P.lifts.inducing.tensorHom_eq]
  rw [← Category.assoc]
  exact ((Iso.eq_comp_inv (P.tensorIso g h V' W')).mpr (P.tensorIso_natural g h f u)).symm

def generators : TensorGenerators k P.Coordinates C where
  functor := P.eval
  ff := fullyFaithfulInducedFunctor _
  generate X := by
    obtain ⟨n,V,⟨e⟩⟩ := exists_rep_decomposition k X
    let Z (i : Fin n) : γ.Component (γ.degree (V i)) :=
      ⟨(V i).rep,(γ.component_simple_rep _ _).mpr rfl⟩
    exact ⟨n,fun i => P.coordinate (Z i),
      ⟨biproduct.mapIso (fun i => P.evaluationIso (Z i)) ≪≫ e.symm⟩⟩

/-- Evaluation of finite families of pairs is a linear tensor equivalence. -/
abbrev reconstruction : Mat_ P.Coordinates ≌ C := P.generators.envelope

end Frame
end CatLib.FusionGrading
