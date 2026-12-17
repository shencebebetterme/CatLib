/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:45:17 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Regular
public import CatLib.FusionCategory.Connection.Root
public import Mathlib.CategoryTheory.Monoidal.End

/-! # The regular component of horizontal translations

An action on a component can extend by zero to the whole connection.
The unit of the action is therefore required to be invertible only at
the root. A retraction of that unit in the opposite direction supplies
the cap in the whole connection. The multiplication constraints are
invertible everywhere.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

attribute [local instance] endofunctorMonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A]
    [Preadditive A] [Preadditive C] {𝕜 : Type*} [Field 𝕜] [Linear 𝕜 A] [Linear 𝕜 C]

/-- Horizontal right translations which commute with the vertical edge `G`.
The regular embedding is the orbit functor at the root `R`. -/
structure RightAction (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 A] [Linear 𝕜 C]
    (L : A ⥤ C ⥤ C) [L.LaxMonoidal] (G : C ⥤ C) (R : C) where
  add : (L ⋙ (evaluation C C).obj R).Additive
  lin : (L ⋙ (evaluation C C).obj R).Linear 𝕜
  ff : (L ⋙ (evaluation C C).obj R).FullyFaithful
  χ : ∀ M, G ⋙ L.obj M ≅ L.obj M ⋙ G
  maps : ∀ {M N : A} (f : M ⟶ N), Factors.Compatible (L.map f) (χ M) (χ N)
  invertible : ∀ M N, IsIso (μ L M N)
  binary : ∀ M N, Factors.Compatible (μ L M N) (joinIso (χ M) (χ N)) (χ (M ⊗ N))
  unit : IsIso ((ε L).app R)
  drop : L.obj (𝟙_ A) ⟶ 𝟭 C
  retract : drop ≫ ε L = 𝟙 _
  unary : ∀ P, drop.app (G.obj P) = (χ (𝟙_ A)).hom.app P ≫ G.map (drop.app P)

namespace RightAction
variable {L : A ⥤ C ⥤ C} [L.LaxMonoidal] {G : C ⥤ C} {R : C}
    (a : RightAction 𝕜 L G R)

abbrev orbit := L ⋙ (evaluation C C).obj R

/-- The binary constraint evaluated on the root. -/
def compare (a : RightAction 𝕜 L G R) (U : A) : orbit (L := L) (R := R) ⋙ L.obj U ≅
    tensorRight U ⋙ orbit (L := L) (R := R) := by
  let := a.invertible
  exact NatIso.ofComponents (fun M => (asIso (μ L M U)).app R)
    (fun f => μ_naturalityₗ L f R)

theorem drop_app (M : A) :
    a.drop.app ((L.obj M).obj R) =
      (μ L M (𝟙_ A)).app R ≫ (L.map (ρ_ M).hom).app R := by
  have unit : (ε L).app ((L.obj M).obj R) ≫ (μ L M (𝟙_ A)).app R ≫
      (L.map (ρ_ M).hom).app R = 𝟙 _ :=
    congr_app (Functor.LaxMonoidal.right_unitality L M).symm R
  have rt : a.drop.app ((L.obj M).obj R) ≫ (ε L).app ((L.obj M).obj R) = 𝟙 _ :=
    congr_app a.retract _
  calc
    _ = a.drop.app ((L.obj M).obj R) ≫ (ε L).app ((L.obj M).obj R) ≫
        (μ L M (𝟙_ A)).app R ≫ (L.map (ρ_ M).hom).app R := by
      rw [unit]
      exact (Category.comp_id _).symm
    _ = _ := by rw [← Category.assoc,rt,Category.id_comp]

omit [Preadditive A] [Preadditive C] in
theorem mult_app {U W : A} (f : U ⊗ U ⟶ W) (M : A) :
    ((μ L U U) ≫ L.map f).app ((L.obj M).obj R) ≫ (μ L M W).app R =
      (L.obj U).map ((μ L M U).app R) ≫ (μ L (M ⊗ U) U).app R ≫
        (L.map ((α_ M U U).hom ≫ M ◁ f)).app R := by
  rw [NatTrans.comp_app,Category.assoc,μ_naturalityᵣ,L.map_comp,NatTrans.comp_app,
    ← Category.assoc ((μ L (M ⊗ U) U).app R),← Category.assoc ((L.obj U).map _),
    associativity_app,Category.assoc]

/-- The horizontal actions restricted to the regular component satisfy
the tensor and cap comparison formulas. -/
def regular (U : A) : Regular 𝕜 (a.χ U) R U where
  F := L ⋙ (evaluation C C).obj R
  add := a.add
  lin := a.lin
  ff := a.ff
  root := by let := a.unit; exact asIso ((ε L).app R)
  a := a.compare U
  mul f := μ L U U ≫ L.map f
  ev p := (μ L U U ≫ L.map p) ≫ a.drop
  flat_mul f := (a.binary U U).comp (a.maps f)
  flat_ev p M := by
    rw [NatTrans.comp_app,NatTrans.comp_app (μ L U U ≫ L.map p) a.drop M,a.unary,← Category.assoc,
      (a.binary U U).comp (a.maps p) M,Category.assoc,G.map_comp]
  mul_app f M := mult_app (L := L) (R := R) f M
  ev_app p M := by
    change ((μ L U U ≫ L.map p) ≫ a.drop).app ((L.obj M).obj R) =
      (L.obj U).map ((μ L M U).app R) ≫ (μ L (M ⊗ U) U).app R ≫
        (L.map ((α_ M U U).hom ≫ M ◁ p ≫ (ρ_ M).hom)).app R
    rw [NatTrans.comp_app,a.drop_app,← Category.assoc,mult_app]
    simp only [L.map_comp,NatTrans.comp_app,Category.assoc]

theorem splits (M N U : A) :
    SplitsAt R (joinIso (a.χ M) (a.χ N)) (a.χ U) := by
  let := a.invertible
  exact SplitsAt.of_iso (asIso (μ L M N)) (a.binary M N)
    (SplitsAt.of_evaluation L a.χ a.maps a.ff (M ⊗ N) U)


section

set_option backward.defeqAttrib.useBackward true in
/-- Swapping left and right tensoring in the regular representation. -/
def swap (W U : A) : tensorLeft W ⋙ tensorRight U ≅ tensorRight U ⋙ tensorLeft W :=
  NatIso.ofComponents (fun M => α_ W M U) (fun f => by simp)

variable (𝕜) [MonoidalPreadditive A] [MonoidalLinear 𝕜 A]

/-- Ordinary right tensor translations give the required comparison
without any additional coherence assumptions. -/
def tensor (W : A) : RightAction 𝕜 (tensoringRight A) (tensorLeft W) (𝟙_ A) where
  add := inferInstanceAs (tensorLeft (𝟙_ A)).Additive
  lin := inferInstanceAs ((tensorLeft (𝟙_ A)).Linear 𝕜)
  ff := (Functor.FullyFaithful.id A).ofIso (leftUnitorNatIso A).symm
  χ := swap W
  maps f M := associator_naturality_right W M f
  invertible _ _ := inferInstance
  binary M N X := by
    rw [joinIso_hom,Category.assoc]
    exact (pentagon W X M N).symm
  unit := inferInstance
  drop := (rightUnitorNatIso A).hom
  retract := (rightUnitorNatIso A).hom_inv_id
  unary X := by
    change (ρ_ (W ⊗ X)).hom = (α_ W X (𝟙_ A)).hom ≫ W ◁ (ρ_ X).hom
    simp

end

end RightAction
end CatLib.Connection
