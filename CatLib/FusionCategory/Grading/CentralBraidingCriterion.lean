/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:48:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LineGeneratorHexagons
public import CatLib.CategoryTheory.Monoidal.FactorHalfBraiding

/-! # Braidings classified by the four equations of Galindo, Definition 5.3 -/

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
variable (r : P.Central)
local notation "R" => RelativeCenter (I)
local notation "U" => RelativeCenter.forget (I)
open Category
set_option backward.isDefEq.respectTransparency false

namespace GeneratorCrossing
variable {P} {X : γ.Homogeneous} (s : P.GeneratorCrossing X.obj)

theorem extend_first (V : D) (e : X ⊗ P.factors.first V ≅ P.factors.first V ⊗ X)
    (h : (J).mapIso e = s.neutral.β V) : (s.extend (Y := X)).β (P.factors.first V) = e := by
  apply Iso.ext
  exact (J).map_injective (congrArg Iso.hom ((s.first V).trans h.symm))

theorem extend_second (g : G) (e : X ⊗ P.factors.second g ≅ P.factors.second g ⊗ X)
    (h : (J).mapIso e = s.line g) : (s.extend (Y := X)).β (P.factors.second g) = e := by
  apply Iso.ext
  exact (J).map_injective (congrArg Iso.hom ((s.second g).trans h.symm))

end GeneratorCrossing

variable [IsMulCommutative G] (c : BraidedCategory (γ.Component 1))

/-- Only equations (5.3)–(5.6), on neutral objects and the chosen lines. -/
def CenterTables.Reduced (s : P.CenterTables r) : Prop :=
  CenterTables.Mixed P r c s ∧ CenterTables.LeftHexagon P r s ∧ CenterTables.RightHexagon P r s

theorem CenterTables.coherent_iff (s : P.CenterTables r) :
    s.Coherent c ↔ CenterTables.Reduced P r c s := by
  refine ⟨fun h => ⟨h.mixed P r,h.hexagons P r⟩,?_⟩
  rintro ⟨mix,l,u⟩
  have lo : P.LineMixed r s.lower c := fun g h V => (mix g h V).2
  have up : P.LineMixed r s.upper (reverseBraiding (D)) := fun g h V => (mix g h V).1
  let a := P.neutralGenerator r s.lower c lo
  let b := s.upperGenerator u
  let d := P.neutralGenerator r s.upper (reverseBraiding (D)) up
  let f := s.lowerGenerator l
  apply P.factors.valid_of_halfBraidings
    (fun V => (a V).extend (Y := P.factors.first V))
    (fun g => (b g).extend (Y := P.factors.second g))
    (fun V => (d V).extend (Y := P.factors.first V))
    (fun g => (f g).extend (Y := P.factors.second g))
  · exact fun V W => (a V).extend_first (X := P.factors.first V) W _ rfl
  · exact fun V g => (a V).extend_second (X := P.factors.first V) g _
      (congrArg Iso.symm (P.lineCross_twist r s.lower g V))
  · exact fun g V => (b g).extend_first (X := P.factors.second g) V _ (P.lineCross_twist r s.upper g V)
  · exact fun g h => (b g).extend_second (X := P.factors.second g) h _ (s.pair_encoded g h)
  · exact fun V W => (d V).extend_first (X := P.factors.first V) W _ rfl
  · exact fun V g => (d V).extend_second (X := P.factors.first V) g _
      (congrArg Iso.symm (P.lineCross_twist r s.upper g V))
  · exact fun g V => (f g).extend_first (X := P.factors.second g) V _ (P.lineCross_twist r s.lower g V)
  · exact fun g h => (f g).extend_second (X := P.factors.second g) h _ (congrArg Iso.symm (s.pair_encoded h g))

/-- Galindo, Theorem 5.4. The classification has no coherence tests on arbitrary
homogeneous objects. The lower automorphism records the inverse crossing. -/
def reducedClassification :
    {b : BraidedCategory C // γ.ExtendsNeutral c b} ≃
      {s : P.CenterTables r // CenterTables.Reduced P r c s} :=
  (P.centerClassification r c).trans (Equiv.subtypeEquivRight (CenterTables.coherent_iff P r c))

end Frame

end CatLib.FusionGrading
