/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:23:24 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SphericalQuotient
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # Ribbon structures on tensor quotients

Braiding, balancing and duality descend along a tensor-stable congruence.
The quotient by negligible morphisms in particular has a ribbon trace that
detects morphisms by composition. This step of Bakalov–Kirillov §3.3 applies
before proving semisimplicity, even for a nonabelian category of tiltings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace TensorStable
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (r : HomRel C) [Congruence r] [TensorStable r]
local notation "Q" => CategoryTheory.Quotient r
local notation "F" => CategoryTheory.Quotient.functor r

/-- The crossing of two objects in the quotient is the class of their crossing. -/
instance quotientBraided : BraidedCategory Q where
  braiding X Y := (F).mapIso (β_ X.as Y.as)
  braiding_naturality_right := by
    rintro X _ _ ⟨f⟩
    exact congrArg (F).map (BraidedCategory.braiding_naturality_right X.as f)
  braiding_naturality_left := by
    rintro _ _ ⟨f⟩ Z
    exact congrArg (F).map (BraidedCategory.braiding_naturality_left f Z.as)
  hexagon_forward X Y Z :=
    congrArg (F).map (BraidedCategory.hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z :=
    congrArg (F).map (BraidedCategory.hexagon_reverse X.as Y.as Z.as)

/-- The identity tensorator of the quotient projection intertwines both crossings. -/
instance projectBraided : (F).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (F).map (β_ X Y).hom = (F).map (β_ X Y).hom ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

/-- The components `[θ_X]` satisfy balancing with respect to the projected braiding. -/
def projectTwist (t : BraidingTwist C) : BraidingTwist Q where
  θ := NatIso.ofComponents (fun X => (F).mapIso (t.θ.app X.as)) (by
    rintro _ _ ⟨f⟩
    exact congrArg (F).map (t.θ.hom.naturality f))
  tensor X Y := congrArg (F).map (t.tensor X.as Y.as)

variable [RigidCategory C] (s : RibbonStructure C)

/-- The projected twist satisfies `[θ_X]ᘁ = [θ_(Xᘁ)]` for the projected duals. -/
def projectRibbon : RibbonStructure Q where
  toBraidingTwist := projectTwist r s.toBraidingTwist
  ribbon X := congrArg (F).map (s.ribbon X.as)

/-- The quotient functor preserves the given twist on the nose. -/
theorem projectRibbon_twist (X : C) :
    (projectRibbon r s).θ.hom.app ((F).obj X) = (F).map (s.θ.hom.app X) := rfl

/-- Projection commutes with closing a ribbon endomorphism, `tr [f] = [tr f]`. -/
theorem projectRibbon_trace {X : C} (f : X ⟶ X) :
    ((projectRibbon r s).trace ((F).map f)).asHom = (F).map (s.trace f).asHom := rfl

/-- Closing both crossings commutes with projection for any pair of objects. -/
theorem projectRibbon_hopfLink (X Y : C) :
    ((projectRibbon r s).trace (doubleBraiding ((F).obj X) ((F).obj Y)).hom).asHom =
      (F).map (s.trace (doubleBraiding X Y).hom).asHom := rfl

end TensorStable

namespace RibbonStructure
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (s : RibbonStructure C)
local notation "T" => s.toBraidingTwist.toPivotal.cyclicTrace k

/-- The relation of agreement against every ribbon trace is stable under both whiskerings. -/
instance trace_tensorStable : TensorStable (T).relation :=
  s.toBraidingTwist.toPivotal.trace_tensorStable k s.isTraceSpherical

/-- The quotient by negligible morphisms has the ribbon structure induced by `s`. -/
@[instance_reducible] def ribbonQuotient : RibbonCategory (T).Quot where
  ribbon := TensorStable.projectRibbon (T).relation s

/-- The quotient preserves all endomorphisms of the unit since `tr a = a` there. -/
theorem project_unit_bijective :
    Function.Bijective ((T).project.map (X := 𝟙_ C) (Y := 𝟙_ C)) := by
  refine ⟨?_, (T).project.map_surjective⟩
  intro f g h
  have rel := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp h
  have e := rel (𝟙 _)
  rw [Category.comp_id, Category.comp_id] at e
  change s.toBraidingTwist.toPivotal.leftTrace f = s.toBraidingTwist.toPivotal.leftTrace g at e
  rwa [PivotalStructure.leftTrace_on_unit, PivotalStructure.leftTrace_on_unit] at e

/-- Scalar endomorphisms of the unit transport to the quotient without a
simplicity or abelian hypothesis on the source. -/
theorem ribbonQuotient_unit_scalars
    (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ (T).Quot))) := by
  exact (End.homEquiv (X := 𝟙_ (T).Quot)).symm.bijective.comp
    ((s.project_unit_bijective k).comp ((End.homEquiv (X := 𝟙_ C)).bijective.comp h))

/-- Scalar formulas for ribbon traces, in particular dimensions and Hopf
links, hold in the quotient exactly when they hold on representatives. -/
theorem ribbonQuotient_trace_eq_smul_iff {X : C} (f : X ⟶ X) (a : k) :
    ((s.ribbonQuotient k).ribbon.trace ((T).project.map f)).asHom = a • 𝟙 (𝟙_ (T).Quot) ↔
      (s.trace f).asHom = a • 𝟙 (𝟙_ C) :=
  (s.project_unit_bijective k).injective.eq_iff

/-- The ribbon trace pairing in the quotient has zero radical. -/
theorem ribbonQuotient_nondegenerate {A B : (T).Quot} (f : A ⟶ B)
    (h : NegligibleMorphism (s.ribbonQuotient k).ribbon f) : f = 0 :=
  s.toBraidingTwist.toPivotal.sphericalQuotient_nondegenerate k s.isTraceSpherical f h

end RibbonStructure
end CatLib
