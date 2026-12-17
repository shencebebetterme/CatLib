/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:03:33 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Components
public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import Mathlib.CategoryTheory.Pi.Basic

/-! # Linear functors out of a split 2-vector space

Evaluation on simple representatives is an equivalence with the category
of families of target objects. To extend a family, act by the corresponding
scalar between equal simple labels and use the additive envelope.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Limits
universe v u w
variable {k : Type w} [Field k] {X Y : TwoVect.{v,u} k}
  (sx : IsSplit k X) (V : SimpleClass X → Y)

open scoped Classical

private def simpleMap (sx : IsSplit k X) (V : SimpleClass X → Y) {i j : SimpleClass X} (f : i.rep ⟶ j.rep) : V i ⟶ V j :=
  if h : i = j then by
    subst j
    exact ((AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (sx _)).symm
      (End.of f)) • 𝟙 (V i)
  else 0

private theorem simpleMap_scalar (i : SimpleClass X) (a : k) :
    simpleMap sx V (a • 𝟙 i.rep) = a • 𝟙 (V i) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (sx _)
  simp only [simpleMap]
  exact congrArg (fun r : k => r • 𝟙 (V i)) (e.symm_apply_apply a)

private theorem simpleMap_id (i : SimpleClass X) :
    simpleMap sx V (𝟙 i.rep) = 𝟙 (V i) := by
  simpa using simpleMap_scalar sx V i 1

private theorem simpleMap_zero (i j : SimpleClass X) :
    simpleMap sx V (0 : i.rep ⟶ j.rep) = 0 := by
  by_cases h : i = j
  · subst j
    simpa using simpleMap_scalar sx V i 0
  · simp [simpleMap, h]

include sx in
private theorem simple_cases {i j : SimpleClass X}
    (P : ∀ j : SimpleClass X, (i.rep ⟶ j.rep) → Prop) (f : i.rep ⟶ j.rep)
    (hz : ∀ j, P j 0) (hs : ∀ r : k, P i (r • 𝟙 i.rep)) : P j f := by
  by_cases z : f = 0
  · rw [z]
    exact hz j
  let := isIso_of_hom_simple z
  have h : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  subst j
  obtain ⟨r,hr⟩ := (sx i.rep).2 (End.of f)
  have w : r • 𝟙 i.rep = f := by simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom hr
  rw [← w]
  exact hs r

private theorem simpleMap_smul {i j : SimpleClass X} (r : k) (f : i.rep ⟶ j.rep) :
    simpleMap sx V (r • f) = r • simpleMap sx V f := by
  apply simple_cases sx (fun j f => simpleMap sx V (r • f) = r • simpleMap sx V f) f
  · intro j
    simp [simpleMap_zero]
  · intro s
    simp only [smul_smul, simpleMap_scalar]

private theorem simpleMap_comp {i j l : SimpleClass X} (f : i.rep ⟶ j.rep)
    (g : j.rep ⟶ l.rep) :
    simpleMap sx V (f ≫ g) = simpleMap sx V f ≫ simpleMap sx V g := by
  apply simple_cases sx (fun j f => ∀ g : j.rep ⟶ l.rep,
    simpleMap sx V (f ≫ g) = simpleMap sx V f ≫ simpleMap sx V g) f _ _ g
  · intro j g
    simp [simpleMap_zero]
  · intro r g
    simp only [Linear.smul_comp, Category.id_comp, simpleMap_id, simpleMap_smul]

private theorem simpleMap_add {i j : SimpleClass X} (f g : i.rep ⟶ j.rep) :
    simpleMap sx V (f + g) = simpleMap sx V f + simpleMap sx V g := by
  by_cases h : i = j
  · subst j
    let e := (AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (sx _)).symm
    simp only [simpleMap]
    change e (End.of f + End.of g) • 𝟙 (V i) =
      e (End.of f) • 𝟙 (V i) + e (End.of g) • 𝟙 (V i)
    rw [map_add, add_smul]
  · simp [simpleMap, h]

attribute [local instance] Abelian.hasFiniteBiproducts

include sx in
/-- A family of target objects is realized by a linear 1-cell. -/
theorem exists_on_simples :
    ∃ F : X ⟶ Y, ∀ i : SimpleClass X, Nonempty (F.obj.obj i.rep ≅ V i) := by
  let I := InducedCategory X (SimpleClass.rep (C := X))
  let J : I ⥤ X := inducedFunctor _
  let E := AdditiveEnvelope.equivalenceOfGenerators J
    (fullyFaithfulInducedFunctor (SimpleClass.rep (C := X))) (fun A => by
      obtain ⟨n,v,⟨e⟩⟩ := (X.semisimple A).exists_rep_decomposition
      exact ⟨n, v, ⟨e.symm⟩⟩)
  let : E.functor.Additive := inferInstanceAs (Mat_.lift J).Additive
  let : E.functor.Linear k := inferInstanceAs ((Mat_.lift J).Linear k)
  let H : I ⥤ Y := {
    obj := V
    map := fun f => simpleMap sx V f.hom
    map_id := fun i => simpleMap_id sx V i
    map_comp := fun f g => simpleMap_comp sx V f.hom g.hom }
  let : H.Additive := ⟨fun {i j f g} => simpleMap_add sx V f.hom g.hom⟩
  let : H.Linear k := ⟨fun f r => simpleMap_smul sx V r f.hom⟩
  refine ⟨homOf (E.inverse ⋙ Mat_.lift H), fun i => ⟨?_⟩⟩
  let A := (Mat_.embedding I).obj i
  exact (Mat_.lift H).mapIso (E.inverse.mapIso ((Mat_.embeddingLiftIso J).app i).symm ≪≫
    E.unitIso.symm.app A) ≪≫ (Mat_.embeddingLiftIso H).app i

/-- Evaluate at chosen representatives of all simple classes. -/
def evaluation (X Y : TwoVect.{v,u} k) : (X ⟶ Y) ⥤ (SimpleClass X → Y) where
  obj F i := F.obj.obj i.rep
  map η i := η.hom.app i.rep
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Giving the images of simple objects determines a 1-cell up to isomorphism,
and the components there determine every 2-cell uniquely. -/
def evaluationEquivalence (sx : IsSplit k X) (Y : TwoVect.{v,u} k) : (X ⟶ Y) ≌ (SimpleClass X → Y) := by
  let E := evaluation X Y
  letI : E.Full := ⟨fun {F G} η => (components sx F G).surjective η⟩
  letI : E.Faithful := ⟨fun {F G} => (components sx F G).injective⟩
  letI : E.EssSurj := ⟨fun W => by
    obtain ⟨F,h⟩ := exists_on_simples sx (Y := Y) W
    let e (i : SimpleClass X) := Classical.choice (h i)
    exact ⟨F, ⟨{ hom := fun i => (e i).hom, inv := fun i => (e i).inv
                 hom_inv_id := funext (fun i => (e i).hom_inv_id)
                 inv_hom_id := funext (fun i => (e i).inv_hom_id) }⟩⟩⟩
  letI : E.IsEquivalence := {}
  exact E.asEquivalence

end CatLib.TwoCategory.TwoVect
