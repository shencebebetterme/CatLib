/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:29:43 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BraidedFunctorClasses
public import CatLib.Models.GradedVec.Twist.BraidedDegrees
public import CatLib.Models.GradedVec.Twist.BraidedFunctorIso

/-! # The quadratic form functor on braided pointed models

The arrows on the graded side are classes of actual linear braided
functors modulo monoidal natural isomorphism. On the quadratic side
they are homomorphisms that preserve the quadratic function.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u

/-- Finite abelian groups equipped with a units-valued quadratic form. -/
structure PreMetricGroup (k : Type u) [Field k] where
  G : Type u
  [group : CommGroup G]
  [finite : Finite G]
  form : PreMetricForm k G

attribute [instance] PreMetricGroup.group PreMetricGroup.finite

namespace PreMetricGroup
variable {k : Type u} [Field k]

/-- An isometry need not be an isomorphism of the underlying groups. -/
abbrev Hom (M N : PreMetricGroup k) :=
  {f : M.G →* N.G // ∀ g, M.form.q g = N.form.q (f g)}

instance : Category (PreMetricGroup k) where
  Hom := Hom
  id _ := ⟨MonoidHom.id _, fun _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun a => (f.property a).trans (g.property _)⟩

end PreMetricGroup

namespace AbelianThreeCocycle
open GradedVec PointedBraidedFusion
variable {k : Type u} [Field k]

/-- A chosen graded presentation of a braided pointed fusion category. -/
structure FusionModel (k : Type u) [Field k] where
  G : Type u
  [group : CommGroup G]
  [finite : Finite G]
  cocycle : cocycles G kˣ

attribute [instance] FusionModel.group FusionModel.finite

namespace FusionModel

abbrev category (M : FusionModel k) : PointedBraidedFusion k where
  carrier := Vec M.cocycle
  fusion := TwistedGradedVec.pointedFusionStructure _ _
  braiding := twistedBraiding M.cocycle.property

abbrev quadratic (M : FusionModel k) : PreMetricGroup k where
  G := M.G
  form := Laws.preMetricForm M.cocycle.property

instance : Category (FusionModel k) where
  Hom M N := M.category ⟶ N.category
  id M := 𝟙 M.category
  comp f g := f ≫ g

/-- Forget the chosen presentation and keep the actual category and functors. -/
def inclusion : FusionModel k ⥤ PointedBraidedFusion k where
  obj := category
  map f := f

def inclusionFullyFaithful : (inclusion (k := k)).FullyFaithful where
  preimage f := f

instance : (inclusion (k := k)).Full := inclusionFullyFaithful.full
instance : (inclusion (k := k)).Faithful := inclusionFullyFaithful.faithful

instance [IsAlgClosed k] : (inclusion (k := k)).EssSurj where
  mem_essImage C := by
    obtain ⟨G, group, finite, v, ⟨e⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k C.carrier
    exact ⟨⟨G, v⟩, ⟨isoOfEquivalence (C := category (⟨G,v⟩ : FusionModel k)) (D := C) e⟩⟩

/-- Apply the degree map to a representative functor. -/
def onDegrees {M N : FusionModel k} (F : Arrow M.category N.category) : M.quadratic ⟶ N.quadratic := by
  let := F.braided
  let := F.additive
  let := F.linear
  exact ⟨degreeMap M.cocycle N.cocycle F.F, degreeMap_isometry M.cocycle N.cocycle F.F⟩

/-- The functor sends a cocycle to its diagonal and a braided functor
to the homomorphism determined by its action on lines. -/
def traceFunctor : FusionModel k ⥤ PreMetricGroup k where
  obj := quadratic
  map {M N} := Quotient.lift onDegrees fun F F' ⟨e,_⟩ => by
    let := F.braided.toMonoidal
    let := F'.braided.toMonoidal
    exact Subtype.ext (degreeMap_eq_of_iso M.cocycle N.cocycle F.F F'.F e)
  map_id M := Subtype.ext (degreeMap_id M.cocycle)
  map_comp {M N T} f g := by
    induction f,g using Quotient.inductionOn₂ with
    | _ F K =>
      let := F.braided.toMonoidal
      let := K.braided.toMonoidal
      exact Subtype.ext (degreeMap_comp M.cocycle N.cocycle T.cocycle F.F K.F)

instance [IsAlgClosed k] : (traceFunctor (k := k)).Faithful where
  map_injective {M N} {f g} := by
    induction f,g using Quotient.inductionOn₂ with
    | _ F K =>
      intro h
      let := F.braided
      let := K.braided
      let := F.additive
      let := K.additive
      let := F.linear
      let := K.linear
      have eq : degreeMap M.cocycle N.cocycle F.F = degreeMap M.cocycle N.cocycle K.F := congrArg Subtype.val h
      apply Quotient.sound
      apply exists_monoidalIso_of_lineIso M.cocycle N.cocycle F.F K.F
      intro a
      obtain ⟨i⟩ := map_line M.cocycle N.cocycle F.F a
      obtain ⟨j⟩ := map_line M.cocycle N.cocycle K.F a
      rw [eq] at i
      exact ⟨i ≪≫ j.symm⟩

instance : (traceFunctor (k := k)).EssSurj where
  mem_essImage T := by
    let q : quadraticForms T.G kˣ := ⟨T.form.q,T.form.inv,T.form.polar_mul⟩
    obtain ⟨v,h⟩ := exists_cocycle q
    let M : FusionModel k := ⟨T.G,v⟩
    refine ⟨M, ⟨?_⟩⟩
    exact { hom := ⟨MonoidHom.id _, fun g => h g⟩
            inv := ⟨MonoidHom.id _, fun g => (h g).symm⟩ }

end FusionModel
end AbelianThreeCocycle
end CatLib
