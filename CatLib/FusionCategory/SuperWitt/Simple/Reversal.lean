/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:10:33 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Intrinsic
public import CatLib.FusionCategory.SubcategoryEquivalence
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Transport of subcategories by braided equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {k C D : Type*} [Field k] [IsAlgClosed k]
  [Category* C] [BraidedFusionCategory k C] [Category* D] [BraidedFusionCategory k D]
  (e : LinearBraidedEquivalence k C D)
local notation "Q" => comapEquivalence k e.equiv

theorem comap_pointed : Q (invertibles k D) = invertibles k C := by
  apply SetLike.ext
  intro i
  let f := e.equiv.functor
  let j := SimpleClass.mapEquivalence f i
  change IsTensorInvertible j.rep ↔ IsTensorInvertible i.rep
  rw [← isTensorInvertible_map_iff f i.rep]
  exact ⟨fun h => h.of_iso (SimpleClass.mapRepIso f i),
    fun h => h.of_iso (SimpleClass.mapRepIso f i).symm⟩

theorem comap_centralizer (T : ClosedSimpleClasses k D) :
    Q T.centralizer = (Q T).centralizer := by
  apply SetLike.ext
  intro i
  change (Q T.centralizer).mem i ↔ (Q T).centralizer.mem i
  rw [← simple_rep,comapEquivalence_property,← simple_rep,centralizer,centralizer,
    centralizerClasses_property,centralizerClasses_property]
  constructor
  · intro h V hv
    exact (centralizes_map_iff e.equiv.functor _ _).mp
      (h _ ((comapEquivalence_property k e.equiv T V).mp hv))
  intro h W hw
  let U := e.equiv.inverse.obj W
  let t : e.equiv.functor.obj U ≅ W := e.equiv.counitIso.app W
  have m := (comapEquivalence_property k e.equiv T U).mpr (T.property.prop_of_iso t.symm hw)
  exact ((centralizes_map_iff e.equiv.functor _ _).mpr (h U m)).of_mono_right t.inv

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

def restrict_equiv (T : ClosedSimpleClasses k D) :
    LinearBraidedEquivalence k (Q T).Category T.Category := by
  let j : LinearBraidedEmbedding k (Q T).Category D :=
    { F := (Q T).property.ι ⋙ e.equiv.functor
      ff := (Q T).property.fullyFaithfulι.comp e.equiv.fullyFaithfulFunctor }
  let h := fun V : (Q T).Category => (comapEquivalence_property k e.equiv T V.obj).mp V.property
  let f := j.restrict T.property h
  let := f.ff.full
  let := f.ff.faithful
  let : f.F.EssSurj := ⟨fun W => by
    rw [show f = j.restrict T.property h from rfl,LinearBraidedEmbedding.restrict_essImage]
    let t := e.equiv.counitIso.app W.obj
    exact ⟨⟨e.equiv.inverse.obj W.obj,(comapEquivalence_property k e.equiv T _).mpr
      (T.property.prop_of_iso t.symm W.property)⟩,⟨t⟩⟩⟩
  let : f.F.IsEquivalence := {}
  exact { equiv := f.F.asEquivalence, braided := f.braided, additive := f.additive, linear := f.linear }

end CatLib.SuperWitt
