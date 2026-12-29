/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:34:05 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.SlotVertex
public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Labels under a linear tensor equivalence of recoupling categories

The source and target may have different multiplicity indices.
A particular channel of dimension one still transforms by a single
nonzero scalar even when other channels have higher multiplicity.
-/

@[expose] public section

universe z
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory MonoidalCategory CatLib.Recoupling

variable {I J k : Type z} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field k]
    {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
    {N : Rules I M} {P : Rules J T} {A : N.Recoupling k} {B : P.Recoupling k}
    (e : A.Space ≌ B.Space)

/-- The simple lines give all isomorphism classes, each exactly once. -/
def lineClasses (A : N.Recoupling k) : I ≃ SimpleClass A.Space :=
  GradedVec.simpleClassEquiv k

/-- The bijection on labels induced by an equivalence of the underlying categories. -/
def labelMap : I ≃ J :=
  A.lineClasses.trans ((SimpleClass.equivOfEquivalence e).trans B.lineClasses.symm)

/-- A choice of identifications `e(L a) ≅ L (r a)` realizing the induced bijection. -/
def labelMapIso (a : I) : e.functor.obj (A.simpleLine a) ≅ B.simpleLine (labelMap e a) := by
  letI : Simple (A.simpleLine a) := GradedVec.simple_line k a
  letI : Simple (B.simpleLine (labelMap e a)) := GradedVec.simple_line k _
  let j := SimpleClass.mapEquivalence e.functor (A.lineClasses a)
  have eq : j = B.lineClasses (labelMap e a) := (B.lineClasses.apply_symm_apply j).symm
  exact (e.functor.mapIso (SimpleClass.repOfIso (A.simpleLine a))).symm ≪≫
    (SimpleClass.mapRepIso e.functor (A.lineClasses a)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep eq) ≪≫ SimpleClass.repOfIso (B.simpleLine (labelMap e a))

variable [e.functor.Monoidal] [e.functor.Linear k]

/-- The induced permutation respects the number of slots in every channel. -/
theorem slots_labelMap (a b c : I) :
    Fintype.card {i : T // P.allows (labelMap e a) (labelMap e b) (labelMap e c) i} =
      Fintype.card {i : M // N.allows a b c i} := by
  let := e.functor.additive_of_preserves_binary_products
  rw [← P.line_multiplicity (k := k), ← N.line_multiplicity (k := k)]
  exact (fusionMultiplicity_congr k (labelMapIso e a).symm (labelMapIso e b).symm
    (labelMapIso e c).symm).trans (fusionMultiplicity_map k e.functor _ _ _)

omit [e.functor.Linear k] in
/-- Compare two chosen vertices in one-dimensional channels. -/
theorem slot_scalar {a b c : I} {a' b' c' : J}
    (i : e.functor.obj (A.simpleLine a) ≅ B.simpleLine a')
    (j : e.functor.obj (A.simpleLine b) ≅ B.simpleLine b')
    (l : e.functor.obj (A.simpleLine c) ≅ B.simpleLine c')
    (m : M) (t : T) (ha : N.allows a b c m) (hb : P.allows a' b' c' t)
    (one : Fintype.card {r : T // P.allows a' b' c' r} = 1) :
    ∃ u : kˣ, mapVertex e.functor i j l (A.slotVertex a b c m) =
      (u : k) • B.slotVertex a' b' c' t := by
  let := e.functor.additive_of_preserves_binary_products
  have hr : Module.finrank k (B.simpleLine c' ⟶ B.simpleLine a' ⊗ B.simpleLine b') = 1 :=
    (P.line_multiplicity (k := k) a' b' c').trans one
  have hne : B.slotVertex a' b' c' t ≠ 0 := P.slotVertex_ne_zero k _ _ _ t hb
  obtain ⟨u, hu⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hr
    (mapVertex e.functor i j l (A.slotVertex a b c m))
  have hn : u ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hu
    exact mapVertex_ne_zero e.functor i j l
      (show A.slotVertex a b c m ≠ 0 from N.slotVertex_ne_zero k a b c m ha) hu.symm
  exact ⟨Units.mk0 u hn,hu.symm⟩

end CatLib.FusionMultiplicity.Rules.Recoupling
