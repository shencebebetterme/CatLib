/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:18:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePairPresentation
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.FusionCategory.Fibonacci.Crossing
public import CatLib.FusionCategory.SubcategoryProduct

/-! # A Fibonacci generator commutes coherently with a complementary factor

On the complementary subcategory the two functors tensoring by the
generator have a natural comparison preserving the trivalent vertex.
Full faithfulness makes any two such comparisons differ by an
idempotent automorphism. This gives the tensor law in that variable.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory RelativeHalfBraiding ClosedSimpleClasses
open Category Limits Semisimple
open scoped Classical goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {S T : ClosedSimpleClasses ℂ C} {A : C} {P : Split A}

/-- A natural exchange with one specified simple generator, normalized
on its trivalent vertex. -/
structure GeneratorCrossing (T : ClosedSimpleClasses ℂ C) {A : C} (P : Split A) where
  β (X : T.Category) : X.obj ⊗ A ≅ A ⊗ X.obj
  naturality {X Y : T.Category} (f : X ⟶ Y) : f.hom ▷ A ≫ (β Y).hom = (β X).hom ≫ A ◁ f.hom
  tr (X : T.Category) : CrossingSquare (β X) (crossTests (β X) (β X)) P.tr

namespace GeneratorCrossing

/-- Extend normalized crossings on simple representatives. -/
theorem of_simples (h : ∀ i : SimpleClass T.Category,
    ∃ s : i.rep.obj ⊗ A ≅ A ⊗ i.rep.obj, CrossingSquare s (crossTests s s) P.tr) :
    Nonempty (GeneratorCrossing T P) := by
  choose v hv using h
  let F := T.property.ι ⋙ tensorRight A
  let G := T.property.ι ⋙ tensorLeft A
  let e := isoOfSimpleComponents ℂ (split_of_isAlgClosed _ ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ)) F G v
  let b (X : T.Category) : X.obj ⊗ A ≅ A ⊗ X.obj := e.app X
  have nat {X Y : T.Category} (f : X ⟶ Y) :
      f.hom ▷ A ≫ (b Y).hom = (b X).hom ≫ A ◁ f.hom := e.hom.naturality f
  refine ⟨b, nat, fun X => ?_⟩
  unfold CrossingSquare
  apply map_ext_simple F (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro i f
  have eq : b i.rep = v i := Iso.ext
    (isoOfSimpleComponents_hom_app ℂ (split_of_isAlgClosed _ ℂ)
      (IsMultifusionCategory.semisimple (k := ℂ)) F G v i)
  have w := CrossingSquare.tensor_comm f.hom (nat f) (nat f)
  have t := hv i
  rw [← eq] at t
  change f.hom ▷ A ≫ _ = f.hom ▷ A ≫ _
  unfold CrossingSquare at t
  rw [← whisker_exchange_assoc,w,← assoc,t,assoc,← whisker_exchange,← assoc,← nat,assoc]

variable (b : GeneratorCrossing T P)
    (d : ∀ i, S.mem i → T.mem i → i = fusionUnitClass ℂ) (a : S.property A) [Simple A]

include d a in
/-- Whiskering by a complementary simple is full on endomorphisms. -/
theorem end_full (X : T.Category) (f : A ⊗ X.obj ⟶ A ⊗ X.obj) :
    ∃ u : X.obj ⟶ X.obj, A ◁ u = f := by
  let F := tensorLeft A
  let := faithful_tensorLeft_of_nonzero ℂ A (Simple.not_isZero _)
  let L := F.mapLinearMap ℂ (X := X.obj) (Y := X.obj)
  have h : Module.finrank ℂ (X.obj ⟶ X.obj) = Module.finrank ℂ (A ⊗ X.obj ⟶ A ⊗ X.obj) := by
    rw [tensorProduct_hom_finrank d a X.property a X.property,finrank_endomorphism_simple_eq_one ℂ A,
      one_mul]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) h).mp F.map_injective f

include d a in
/-- The normalized crossing is unique, even on nonsimple objects. -/
theorem unique (X : T.Category) (s : X.obj ⊗ A ≅ A ⊗ X.obj)
    (hs : CrossingSquare s (crossTests s s) P.tr) : b.β X = s := by
  obtain ⟨u,hu⟩ := end_full d a X ((b.β X).inv ≫ s.hom)
  have r : s.hom = (b.β X).hom ≫ A ◁ u := by rw [hu,Iso.hom_inv_id_assoc]
  have l : s.hom = u ▷ A ≫ (b.β X).hom := r.trans (b.naturality (ObjectProperty.homMk u : X ⟶ X)).symm
  have e : (crossTests s s).hom = u ▷ (A ⊗ A) ≫
      (crossTests (b.β X) (b.β X)).hom ≫ (A ⊗ A) ◁ u := by
    simp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
    rw [show s.hom ▷ A = (u ▷ A ≫ (b.β X).hom) ▷ A by rw [← l],
      show A ◁ s.hom = A ◁ ((b.β X).hom ≫ A ◁ u) by rw [← r]]
    monoidal
  have h := b.tr X
  unfold CrossingSquare at h hs
  rw [e,whisker_exchange_assoc,← assoc _ (crossTests _ _).hom,h,assoc (b.β X).hom,← assoc (u ▷ A) (b.β X).hom,← l,
    ← whisker_exchange] at hs
  have m : A ◁ u = 𝟙 _ := by
    have i := congrArg (· ≫ P.mul ▷ X.obj) ((cancel_epi s.hom).mp hs)
    simpa [← comp_whiskerRight,P.tr_mul] using i
  exact Iso.ext (by rw [r,m,comp_id])

include d a in
/-- The exchange respects multiplication in the complementary subcategory. -/
theorem tensor (X Y : T.Category) :
    b.β (X ⊗ Y) = crossProduct (b.β X) (b.β Y) := by
  apply b.unique d a
  have e := crossProduct_natural P.tr (x := b.β X) (x' := crossTests (b.β X) (b.β X))
    (y := b.β Y) (y' := crossTests (b.β Y) (b.β Y)) (b.tr X) (b.tr Y)
  rw [crossProduct_crossTests] at e
  exact e

include d a in
theorem exists_of_commutes (dim : fusionFPDim ℂ A = φ)
    (comm : ∀ X : T.Category, Simple X → Nonempty (X.obj ⊗ A ≅ A ⊗ X.obj)) :
    Nonempty (GeneratorCrossing T P) := by
  apply of_simples
  intro i
  let := T.simple_underlying i.rep
  let := simple_tensorProduct d a i.rep.property
  obtain ⟨s⟩ := comm i.rep inferInstance
  exact P.exists_cross_tr s dim

end GeneratorCrossing
end CatLib.Fibonacci
