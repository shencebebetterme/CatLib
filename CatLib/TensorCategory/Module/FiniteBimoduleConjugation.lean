/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:04:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.RightExactBimodule
public import CatLib.TensorCategory.Module.BimoduleConjugation
public import CatLib.CategoryTheory.Monoidal.Marking

/-! # Conjugation on right exact bimodule endofunctors

A bimodule equivalence and its inverse preserve colimits, so conjugation
restricts to right exact endofunctors. The embedding into all bimodule
functors determines the monoidal structure and the comparison on maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 3072
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    {M N : FiniteBimoduleCategory k C D}
    (T : BimoduleFunctor C D M.carrier N.carrier) [T.toFunctor.IsEquivalence]

local notation "A" => BimoduleFunctor C D M.carrier M.carrier
local notation "B" => BimoduleFunctor C D N.carrier N.carrier
local notation "K" => CategoryTheory.Equivalence.functor (reversedEquivalence T.conjugation)

/-- An equivalence of bimodules is a linear right exact functor. -/
theorem equivalence_rightExact : rightExactLinear k M.carrier N.carrier T.toFunctor :=
  ⟨inferInstanceAs (PreservesFiniteColimits T.toFunctor), ModuleFunctor.linearOfAction k T.toModuleFunctor⟩

local instance inverse_equivalence : T.inverse.toFunctor.IsEquivalence :=
  inferInstanceAs T.toFunctor.inv.IsEquivalence

theorem conjugate_rightExact (X : M.endCat) :
    rightExactLinear k N.carrier N.carrier
      ((K).obj (M.endEmbedding.obj X)).unmop.toFunctor :=
  rightExactLinear_comp k _ (rightExactLinear_comp k _
    (equivalence_rightExact T.inverse) X.1.unmop.property) (equivalence_rightExact T)

/-- Conjugation, retaining both lineators and the right exactness property. -/
def conjugate : M.endCat ⥤ N.endCat where
  obj X := N.liftBimodule ((K).obj (M.endEmbedding.obj X)).unmop (conjugate_rightExact T X)
  map f := N.liftBimoduleMap ((K).map (M.endEmbedding.map f)).unmop
  map_id X := N.endEmbedding.map_injective (by
    rw [CategoryTheory.Functor.map_id]
    exact (M.endEmbedding ⋙ (K)).map_id X)
  map_comp f g := N.endEmbedding.map_injective (by
    rw [CategoryTheory.Functor.map_comp N.endEmbedding]
    exact (M.endEmbedding ⋙ (K)).map_comp f g)

/-- Conjugation strictly agrees with conjugation before restricting. -/
def conjugateComparison : conjugate T ⋙ N.endEmbedding ≅ M.endEmbedding ⋙ (K) := Iso.refl _

instance : (conjugate T).IsEquivalence where
  faithful := (conjugateComparison T).faithful_of_comp
  full := CategoryTheory.Functor.Full.of_comp_faithful_iso (conjugateComparison T)
  essSurj := ⟨fun Y => by
    let e := reversedEquivalence T.conjugation
    let A' := e.inverse.obj (N.endEmbedding.obj Y)
    have h : rightExactLinear k M.carrier M.carrier A'.unmop.toFunctor :=
      rightExactLinear_comp k _ (equivalence_rightExact T)
        (rightExactLinear_comp k _ Y.1.unmop.property (equivalence_rightExact T.inverse))
    exact ⟨M.liftBimodule A'.unmop h,
      ⟨N.endEmbedding.preimageIso (e.counitIso.app (N.endEmbedding.obj Y))⟩⟩⟩

instance : (conjugate T).Monoidal :=
  (exists_monoidal_lift _ _ (conjugateComparison T)).choose

instance : (conjugateComparison T).hom.IsMonoidal :=
  (exists_monoidal_lift _ _ (conjugateComparison T)).choose_spec

instance : (conjugate T).Additive := by
  let : T.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨fun {X Y f g} => by
    apply N.endEmbedding.map_injective
    apply Quiver.Hom.unmop_inj
    exact T.conjugation.functor.map_add
      (f := (M.endEmbedding.map f).unmop) (g := (M.endEmbedding.map g).unmop)⟩

instance : (conjugate T).Linear k := by
  let : T.toFunctor.Linear k := (equivalence_rightExact T).2
  exact ⟨fun {X Y} f r => by
    apply N.endEmbedding.map_injective
    apply Quiver.Hom.unmop_inj
    exact T.conjugation.functor.map_smul r (M.endEmbedding.map f).unmop⟩

end CatLib.FiniteBimoduleCategory
