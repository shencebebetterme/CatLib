/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:37:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossingSquare
public import CatLib.FusionCategory.Grading.CentralTrees

/-! # Extending a half-braiding from the neutral component and the chosen lines -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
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
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

open RelativeHalfBraiding CrossingSquare
local notation "H" => γ.Homogeneous
variable {X : C}
set_option backward.isDefEq.respectTransparency false

/-- Crossing the two kinds of generators. Two squares cover interchanging
a line with a neutral object and multiplying a pair of lines. -/
structure GeneratorCrossing (X : C) where
  neutral : RelativeHalfBraiding (I) X
  line (g : G) : X ⊗ P.X g ≅ P.X g ⊗ X
  move (V : γ.Component 1) (g : G) : V.obj ⊗ P.X g ≅ P.X g ⊗ V.obj
  swap (V : γ.Component 1) (g : G) :
    CrossingSquare (crossTests (neutral.β V) (line g)) (crossTests (line g) (neutral.β V))
      (move V g).hom
  product (g h : G) :
    CrossingSquare (crossTests (neutral.β (P.factor g h)) (line (g*h)))
      (crossTests (line g) (line h)) (P.factorIso g h).hom

namespace GeneratorCrossing
variable {P} (s : P.GeneratorCrossing X)

def pair (V : D) (g : G) : X ⊗ (V.obj ⊗ P.X g) ≅ (V.obj ⊗ P.X g) ⊗ X :=
  crossTests (s.neutral.β V) (s.line g)

theorem pair_natural (V W : D) (g h : G) (f : V.obj ⊗ P.X g ⟶ W.obj ⊗ P.X h) :
    CrossingSquare (s.pair V g) (s.pair W h) f := by
  by_cases e : g = h
  · subst h
    let := (P.inv g).isEquivalence_tensorRight
    let b := (tensorRight (P.X g)).preimage (X := V.obj) (Y := W.obj) f
    have a : b ▷ P.X g = f := (tensorRight (P.X g)).map_preimage f
    have n : CrossingSquare (s.neutral.β V) (s.neutral.β W) b :=
      s.neutral.naturality ((γ.component k C 1).homMk b)
    have d := n.tensor (CrossingSquare.refl (s.line g))
    rw [tensorHom_id,a] at d
    exact d
  have hv : γ.component k C g (V.obj ⊗ P.X g) := ((P.chart g).toFunctor.obj V).property
  have hw : γ.component k C h (W.obj ⊗ P.X h) := ((P.chart h).toFunctor.obj W).property
  rw [γ.hom_eq_zero_of_ne hv hw e f]
  simp [CrossingSquare]

def split (P : γ.Frame) (Y : H) : Y.obj ≅ (P.factors.left Y).obj ⊗ P.X Y.degree :=
  (J).mapIso (P.factors.decompose Y)

def cross (Y : H) : X ⊗ Y.obj ≅ Y.obj ⊗ X :=
  CrossingSquare.transport (s.pair (P.factors.left Y) Y.degree) (split P Y).symm

theorem split_cross (Y : H) :
    CrossingSquare (s.cross Y) (s.pair (P.factors.left Y) Y.degree) (split P Y).hom :=
  (transport_hom _ (split P Y).symm).symm

theorem pair_cross (V : D) (g : G) (Y : H) (f : V.obj ⊗ P.X g ⟶ Y.obj) :
    CrossingSquare (s.pair V g) (s.cross Y) f := by
  have w := (s.pair_natural V (P.factors.left Y) g Y.degree (f ≫ (split P Y).hom)).comp
    (s.split_cross Y).symm
  rwa [Category.assoc,Iso.hom_inv_id,Category.comp_id] at w

theorem natural (Y Z : H) (f : Y.obj ⟶ Z.obj) : CrossingSquare (s.cross Y) (s.cross Z) f := by
  have w := (s.split_cross Y).comp
    (s.pair_cross _ _ Z ((split P Y).inv ≫ f))
  rwa [Iso.hom_inv_id_assoc] at w

theorem neutral_tensor (V W : D) :
    s.neutral.β (V ⊗ W) = crossTests (s.neutral.β V) (s.neutral.β W) :=
  Iso.ext (RelativeCenter.inclusion_hexagon (P := γ.component k C 1) ⟨X,s.neutral⟩ V W)

theorem tensor (Y Z : H) : s.cross (Y ⊗ Z) = crossTests (s.cross Y) (s.cross Z) := by
  let A := P.factors.left Y
  let B := P.factors.left Z
  let g := Y.degree
  let h := Z.degree
  let i := pairMap A.obj (s.move B g) (P.factorIso g h)
  let e : (((A ⊗ B) ⊗ P.factor g h : D).obj ⊗ P.X (g*h)) ≅ (Y.obj ⊗ Z.obj) :=
    i ≪≫ ((split P Y).symm ⊗ᵢ (split P Z).symm)
  refine CrossingSquare.unique (e := e) (s.pair_cross ((A ⊗ B) ⊗ P.factor g h) (g*h) (Y ⊗ Z) e.hom) ?_
  unfold pair
  rw [s.neutral_tensor,s.neutral_tensor]
  exact (pairMap_hom (s.neutral.β A) (s.swap B g) (s.product g h)).comp
    ((s.split_cross Y).symm.tensor (s.split_cross Z).symm)

theorem neutral_unit : s.neutral.β (𝟙_ D) = ρ_ X ≪≫ (λ_ X).symm := by
  let V := 𝟙_ D
  have n : CrossingSquare (s.neutral.β (V ⊗ V)) (s.neutral.β V) (λ_ V.obj).hom :=
    s.neutral.naturality (λ_ V).hom
  rw [s.neutral_tensor] at n
  let : (tensorRight ((I).obj V)).Faithful := ⟨by
    intro A B f g w
    change f ▷ 𝟙_ C = g ▷ 𝟙_ C at w
    simpa using congrArg (fun u => (ρ_ A).inv ≫ u ≫ (ρ_ B).hom) w⟩
  apply crossTests_injective (s.neutral.β V)
  exact CrossingSquare.unique (e := (λ_ V.obj).symm) n.symm (left_unit (s.neutral.β V)).symm

theorem second (g : G) : s.cross (P.factors.second g) = s.line g := by
  refine CrossingSquare.unique (e := λ_ (P.X g))
    (s.pair_cross (𝟙_ D) g (P.factors.second g) (λ_ (P.X g)).hom) ?_
  unfold pair
  rw [s.neutral_unit]
  exact left_unit _

theorem first (A : D) : s.cross (P.factors.first A) = s.neutral.β A := by
  let := (P.inv 1).isEquivalence_tensorRight
  apply crossTests_injective (s.line 1)
  have w := s.pair_cross A 1 (P.factors.first A ⊗ P.factors.second 1) (𝟙 _)
  rw [s.tensor,s.second] at w
  exact CrossingSquare.unique (e := Iso.refl _) w (CrossingSquare.refl _)

def extend {Y : H} (b : P.GeneratorCrossing Y.obj) : HalfBraiding Y where
  β Z := InducedCategory.isoMk (b.cross Z)
  naturality f := InducedCategory.hom_ext (b.natural _ _ f.hom)
  monoidal U V := InducedCategory.hom_ext (congrArg Iso.hom (b.tensor U V))

end GeneratorCrossing
end Frame

end CatLib.FusionGrading
