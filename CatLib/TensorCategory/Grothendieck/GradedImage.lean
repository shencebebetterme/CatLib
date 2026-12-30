/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:57:38 +08:00
-/
module

public import CatLib.TensorCategory.Grothendieck.GradingTransport
public import CatLib.FusionRing.Grading.SupportMap
public import CatLib.CategoryTheory.Abelian.SubquotientImageFiniteness

/-! # Images of simple objects and induced maps of grading groups

An exact functor taking simples to simples cannot acquire additional
simple labels by passage to subquotients. For a dominant tensor functor
of this kind the universal grading group of the target is consequently
a quotient of that of the source.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k l : Type*) [Field k] [Field l]
    {C D : Type*} [Category* C] [Abelian C] [Linear k C]
    [Category* D] [Abelian D] [Linear l D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (sim : ∀ X, Simple X → Simple (F.obj X))
local notation "m" => SimpleClass.map F sim

section
variable [LocallyFinite k C] [LocallyFinite l D]
include k l

theorem SimpleClass.subquotientImage_rep_iff (i : SimpleClass D) :
    subquotientImage F i.rep ↔ i ∈ Set.range (m) := by
  constructor
  · rintro ⟨X,h⟩
    let s := (LocallyFinite.finite_length (k := k) X).some
    have mem := (s.map F sim).mem_factors_of_subquotient l h
    rw [i.of_rep, s.factors_map F sim, Multiset.mem_map] at mem
    obtain ⟨j,_,e⟩ := mem
    exact ⟨j,e⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j.rep,_, (SimpleClass.repMapIso F sim j).hom, 𝟙 _, inferInstance, inferInstance⟩

theorem IsDominant.surjective_simpleMap (dom : IsDominant F) :
    Function.Surjective (m) :=
  fun i => (SimpleClass.subquotientImage_rep_iff k l F sim i).mp (dom i.rep)

end

namespace GrothendieckRing
variable [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MultiringCategory l D] [F.Monoidal]
local notation "Bc" => compositionPositiveBasis (C := C) k
local notation "Ed" => compositionPositiveBasis (C := D) l

theorem composition_support_image (i j r : SimpleClass C) (h : (Bc).coeff i j r ≠ 0) :
    (Ed).coeff (m i) (m j) (m r) ≠ 0 :=
  (composition_coeff_image_ne_zero_iff k l F sim i j (m r)).mpr ⟨r,rfl,h⟩

def universalGradingMap :
    (Bc).UniversalGradingGroup →* (Ed).UniversalGradingGroup :=
  PositiveBasis.universalGradingMap (m) (composition_support_image k l F sim)

theorem universalGradingMap_degree (i : SimpleClass C) :
    universalGradingMap k l F sim ((Bc).universalGrading.degree i) =
      (Ed).universalGrading.degree (m i) :=
  PositiveBasis.universalGradingMap_degree (m) (composition_support_image k l F sim) i

theorem universalGradingMap_surjective (dom : IsDominant F) :
    Function.Surjective (universalGradingMap k l F sim) :=
  PositiveBasis.universalGradingMap_surjective (m) (composition_support_image k l F sim)
    (dom.surjective_simpleMap k l F sim)

end GrothendieckRing
end CatLib
