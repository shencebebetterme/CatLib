/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:46:30 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalEnvelope

/-! # Tensor equivalences from additive generators

Suppose two fully faithful linear tensor functors `J : H ⥤ C` and `F : H ⥤ D`
generate their targets by finite sums. Extending each to matrices gives a tensor
equivalence `E : C ≌ D` and a monoidal natural isomorphism `J ⋙ E.functor ≅ F`.
In particular, no choice of decompositions needs to respect tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k]
    (H C D : Type (u+1)) [Category.{u} H] [Category.{u} C] [Category.{u} D]
    [Preadditive H] [Preadditive C] [Preadditive D] [Linear k H] [Linear k C] [Linear k D]
    [MonoidalCategory H] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive H] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasFiniteBiproducts C] [HasFiniteBiproducts D]

/-- A fully faithful tensor realization of `H` that generates `C` by finite sums. -/
structure TensorGenerators where
  functor : H ⥤ C
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [monoidal : functor.Monoidal]
  ff : functor.FullyFaithful
  generate (X : C) : ∃ (n : ℕ) (s : Fin n → H), Nonempty ((⨁ fun i => functor.obj (s i)) ≅ X)

attribute [instance] TensorGenerators.additive TensorGenerators.linear TensorGenerators.monoidal

namespace TensorGenerators
variable {k H C D} (J : TensorGenerators k H C) (F : TensorGenerators k H D)

/-- Formal sums realize the whole target, with functor `M ↦ ⨁ i, J(Mᵢ)`. -/
def envelope : Mat_ H ≌ C := equivalenceOfGenerators J.functor J.ff J.generate

instance : J.envelope.functor.Monoidal := liftMonoidal J.functor
instance : J.envelope.functor.Additive := (inferInstance : (Mat_.lift J.functor).Additive)
instance : J.envelope.functor.Linear k := (inferInstance : (Mat_.lift J.functor).Linear k)

def restriction : Mat_.embedding H ⋙ J.envelope.functor ≅ J.functor :=
  singletonLiftIso J.functor

instance : J.restriction.hom.IsMonoidal := singletonLiftIso_monoidal J.functor

/-- The comparison remembers its monoidal identification on all generators. -/
structure Comparison where
  equiv : C ≌ D
  [additive : equiv.functor.Additive]
  [linear : equiv.functor.Linear k]
  [monoidal : equiv.functor.Monoidal]
  iso : J.functor ⋙ equiv.functor ≅ F.functor
  [compatible : iso.hom.IsMonoidal]

attribute [instance] Comparison.additive Comparison.linear Comparison.monoidal Comparison.compatible

/-- Extend a comparison on tensor generators to the ambient categories. -/
def compare : J.Comparison F := by
  let e := J.envelope
  let f := F.envelope
  letI := e.inverseMonoidal
  let a := e.inverse ⋙ f.functor
  let i := Functor.isoWhiskerRight J.restriction.symm a ≪≫
      Functor.associator (Mat_.embedding H) e.functor a ≪≫
      Functor.isoWhiskerLeft (Mat_.embedding H) (e.funInvIdAssoc f.functor) ≪≫ F.restriction
  have h : (e.funInvIdAssoc f.functor).hom.IsMonoidal :=
    (inferInstance : NatTrans.IsMonoidal ((Functor.associator e.functor e.inverse f.functor).inv ≫
      Functor.whiskerRight e.unitIso.inv f.functor ≫ f.functor.leftUnitor.hom))
  exact { equiv := e.symm.trans f
          additive := (inferInstance : a.Additive)
          linear := (inferInstance : a.Linear k)
          monoidal := (inferInstance : a.Monoidal)
          iso := i
          compatible := (inferInstance : NatTrans.IsMonoidal
            (Functor.whiskerRight J.restriction.inv a ≫
              (Functor.associator (Mat_.embedding H) e.functor a).hom ≫
              Functor.whiskerLeft (Mat_.embedding H) (e.funInvIdAssoc f.functor).hom ≫
              F.restriction.hom)) }

end TensorGenerators
end CatLib
