/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:58:29 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GradedTensorMaps
public import CatLib.FusionCategory.Grading.CrossedCoordinates
public import CatLib.CategoryTheory.Monoidal.InvertibleMap

/-! # Graded tensor functors in crossed product coordinates

Object, tensorator and transformation formulas in Galindo,
*Crossed product tensor categories*, Theorem 4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B] [Fintype (SimpleClass B)]
    (γ : FusionGrading k C G) (δ : FusionGrading k B G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ δ}
namespace Frame
open Functor.Monoidal Functor.LaxMonoidal
variable (P : γ.Frame) (Q : δ.Frame) (F : γ.GradedMaps δ)
local notation "E" => δ.Component 1

def presentation : γ.Presentation P.Coordinates where
  generators := P.generators
  degree X := X.1
  member := P.support
  cover X := ⟨P.coordinate X,rfl,⟨P.evaluationIso X⟩⟩

variable (δ) in
/-- The local equivalence with the tensor product given by the crossed formula. -/
def mapEquivalence : γ.GradedMaps δ ≌ P.presentation.Maps δ :=
  P.presentation.gradedMapEquivalence δ

/-- The neutral restriction on objects. -/
def base (V : D) : E := ⟨F.functor.obj V.obj, F.preserves _ _ V.property⟩

/-- The neutral shift in the image of the degree generator. -/
def shift (g : G) : E :=
  ⟨F.functor.obj (P.X g) ⊗ (Q.X g)ᘁ,
    δ.neutral_tensor_rightDual ⟨_,F.preserves _ _ (P.line g).property⟩ (Q.line g)⟩

theorem shift_invertible (g : G) : IsTensorInvertible (P.shift Q F g) := by
  let U := P.shift Q F g
  have a : IsTensorInvertible U.obj :=
    ((P.inv g).map F.functor).tensor ((Q.inv g).dual _)
  let V : E := ⟨U.objᘁ, by simpa using δ.rightDual_support U.property⟩
  let := (a.pairing_isIso (U.objᘁ : B)).2
  exact FiniteTensorCategory.invertible_of_rightInverse k (Y := V)
    ((δ.component k B 1).isoMk (asIso (η_ U.obj (U.objᘁ : B))).symm)

def shiftIso (g : G) : (P.shift Q F g).obj ⊗ Q.X g ≅ F.functor.obj (P.X g) := by
  let Z := Q.X g
  let := ((Q.inv g).pairing_isIso (Zᘁ : B)).1
  exact (α_ _ (Zᘁ : B) Z) ≪≫
    (Iso.refl _ ⊗ᵢ asIso (ε_ Z (Zᘁ : B))) ≪≫ ρ_ _

/-- F[V,g] ≅ [H(V) ⊗ θ(g),g]. -/
def imageIso (g : G) (V : D) :
    (base F V ⊗ P.shift Q F g).obj ⊗ Q.X g ≅ F.functor.obj (V.obj ⊗ P.X g) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (P.shiftIso Q F g) ≪≫ μIso F.functor _ _

theorem imageIso_natural (g : G) {V W : D} (f : V ⟶ W) :
    F.functor.map f.hom ▷ (P.shift Q F g).obj ▷ Q.X g ≫ (P.imageIso Q F g W).hom =
      (P.imageIso Q F g V).hom ≫ F.functor.map (f.hom ▷ P.X g) := by
  simp only [imageIso, Iso.trans_hom, whiskerLeftIso_hom, μIso_hom, Category.assoc]
  dsimp only [base]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, μ_natural_left]

/-- Comparison Π(g,h) obtained by evaluating the tensorator on two lines. -/
def shiftProduct (g h : G) :
    Q.product g h (P.shift Q F g) (P.shift Q F h) ≅
      base F (P.factor g h) ⊗ P.shift Q F (g*h) :=
  (Q.chart (g*h)).toFunctor.preimageIso ((δ.component k B (g*h)).isoMk
    (Q.tensorIso g h _ _ ≪≫ (P.shiftIso Q F g ⊗ᵢ P.shiftIso Q F h) ≪≫
      μIso F.functor _ _ ≪≫ F.functor.mapIso (P.factorIso g h).symm ≪≫
      (P.imageIso Q F (g*h) (P.factor g h)).symm))

variable {F} {T : γ.GradedMaps δ}

/-- The 2-cell on [V,g] is the tensor product of its two components. -/
theorem cell_formula (a : Cell F T) (V : D) (g : G) :
    μ F.functor V.obj (P.X g) ≫ a.iso.hom.app (V.obj ⊗ P.X g) =
      (a.iso.hom.app V.obj ⊗ₘ a.iso.hom.app (P.X g)) ≫ μ T.functor _ _ :=
  a.compatible.tensor _ _

theorem cell_ext (a b : Cell F T)
    (hv : ∀ V : D, a.iso.hom.app V.obj = b.iso.hom.app V.obj)
    (hg : ∀ g, a.iso.hom.app (P.X g) = b.iso.hom.app (P.X g)) : a = b := by
  apply Cell.ext
  apply Iso.ext
  apply γ.homogeneousGenerators.nat_ext
  intro X
  let e := (P.chart X.degree).toFunctor.asEquivalence
  let Z : γ.Component X.degree := ⟨X.obj,X.member⟩
  let V := e.inverse.obj Z
  let i : V.obj ⊗ P.X X.degree ≅ X.obj :=
    (γ.component k C X.degree).ι.mapIso (e.counitIso.app Z)
  have eq : a.iso.hom.app (V.obj ⊗ P.X X.degree) = b.iso.hom.app (V.obj ⊗ P.X X.degree) := by
    apply (cancel_epi (μ F.functor V.obj (P.X X.degree))).mp
    rw [P.cell_formula a, P.cell_formula b, hv V, hg]
  apply (cancel_epi (F.functor.map i.hom)).mp
  exact (a.iso.hom.naturality i.hom).trans
    (by rw [eq]; exact (b.iso.hom.naturality i.hom).symm)

end Frame
end CatLib.FusionGrading
