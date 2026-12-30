/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:16:21 +08:00
-/
module

public import CatLib.Modular.LiftEquations
public import CatLib.FusionCategory.Deformation.SimpleTensoratorEquations

/-! # Finite coordinates for modular-data lifts

The unknowns are a morphism and a candidate inverse on each ordered pair of
simple representatives. Every such tuple extends uniquely to a pair of
natural transformations. Evaluating the defects on pairs and triples of
simples yields the full lifting ideal in any finite basis of the test space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Semisimple
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace DavydovYetter

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalCategory D] [MonoidalPreadditive D] (k : Type*) [Field k]
    [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- Independent variables, two morphisms for each ordered pair. -/
abbrev TensoratorParameters :=
  (∀ i j : SimpleClass C, F.obj i.rep ⊗ F.obj j.rep ⟶ F.obj (i.rep ⊗ j.rep)) ×
  (∀ i j : SimpleClass C, F.obj (i.rep ⊗ j.rep) ⟶ F.obj i.rep ⊗ F.obj j.rep)

/-- No naturality constraints on these variables remain in the split case. -/
def tensoratorComponents (sp : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X) :
    TensoratorPairs F ≃ₗ[k] TensoratorParameters F := by
  let (X : C) : ((curriedTensorPre F).obj X).Additive :=
    inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
  let (X : C) : ((curriedTensorPost F).obj X).Additive :=
    inferInstanceAs (tensorLeft X ⋙ F).Additive
  let (X : C) : ((curriedTensorPre F).obj X).Linear k :=
    inferInstanceAs ((F ⋙ tensorLeft (F.obj X)).Linear k)
  let (X : C) : ((curriedTensorPost F).obj X).Linear k :=
    inferInstanceAs ((tensorLeft X ⋙ F).Linear k)
  exact (bilinearComponents k sp ss sp ss (curriedTensorPre F) (curriedTensorPost F)).prodCongr
    (bilinearComponents k sp ss sp ss (curriedTensorPost F) (curriedTensorPre F))

end DavydovYetter

open DavydovYetter

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    {r : RibbonStructure C} {s : RibbonStructure D}
    (e : ModularDataEquiv k r s) (E : C ≌ D) [E.functor.Linear k]
    (a : SimpleClass.equivOfEquivalence E = e.labels)

namespace ModularDataEquiv

include a in
/-- Liftability tested entirely on arbitrary morphisms indexed by pairs
of simple objects and equations indexed by pairs and triples. -/
theorem lifts_iff_on_simples :
    e.Lifts ↔
      letI := E.functor.additive_of_preserves_binary_products
      let b := tensoratorComponents k E.functor (split_of_isAlgClosed C k)
        (IsMultifusionCategory.semisimple (k := k))
      ∃ x : TensoratorParameters E.functor,
        braidedTests k E.functor (braidedDefect k E.functor (b.symm x)) = 0 := by
  let := E.functor.additive_of_preserves_binary_products
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let b := tensoratorComponents k E.functor (split_of_isAlgClosed C k) ss
  rw [e.lifts_iff_zero E a]
  exact (b.symm.exists_congr_right (q := fun t => braidedDefect k E.functor t = 0)).symm.trans
    (exists_congr fun x => ((map_eq_zero_iff _ (braidedTests_injective k E.functor ss)).symm))

end ModularDataEquiv

namespace SimpleClass

variable (k) {ι : Type*} (b : Module.Basis ι k (BraidedTests E.functor))

/-- The scalar equations in a specified basis of the simple tests. -/
def braidedEquations :=
  letI := E.functor.additive_of_preserves_binary_products
  letI := finite_twoCochain k E.functor
  letI := finite_inverseTwoCochain k E.functor
  fun i => Affine.EquationIdeal.component
    ((braidedTests k E.functor).isPolyMap.comp (braidedDefect_poly k E.functor)) (b.coord i)

omit [IsAlgClosed k] [E.functor.Linear k] in
theorem braidedIdeal_eq_span [Fintype ι] :
    braidedIdeal k E = Ideal.span (Set.range (braidedEquations k E b)) := by
  let := E.functor.additive_of_preserves_binary_products
  let := finite_twoCochain k E.functor
  let := finite_inverseTwoCochain k E.functor
  exact (braidedIdeal_eq_tests k E.functor (IsMultifusionCategory.semisimple (k := k))).trans
    (Affine.EquationIdeal.coordinates _ b)

end SimpleClass

namespace ModularDataEquiv

include a in
/-- A finite family of scalar polynomial equations tests a prescribed lift. -/
theorem lifts_iff_coordinates {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (BraidedTests E.functor)) :
    e.Lifts ↔ Ideal.span (Set.range (SimpleClass.braidedEquations k E b)) ≠ ⊤ := by
  rw [← SimpleClass.braidedIdeal_eq_span]
  exact e.lifts_iff_proper E a

end ModularDataEquiv
end CatLib
