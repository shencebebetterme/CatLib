/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:13:40 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.CategoryTheory.Dagger.FullyFaithful
public import CatLib.TensorCategory.Unitary.TensorRepresentatives
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization

/-! # Resizing unitary fusion categories and marked realizations

Ordinary transport of a monoidal structure can use nonunitary
comparison isomorphisms. Instead pull back the C*-norm and choose
unitary representatives for the unit and each binary product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory CatLib.Unitary
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v

namespace UnitaryFusionCategory

theorem exists_model_in_universes (C : Type*) [Category* C] [UFC C] :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : UFC B) (e : B ≌ C) (_ : e.functor.Monoidal),
      IsUnitaryMonoidalEquivalence e.functor := by
  obtain ⟨B,c,f,e,l,_⟩ := FusionCategory.exists_model_in_universes.{u,v} ℂ C
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := CStarCategory.ofFullyFaithful e.fullyFaithfulFunctor
  have d : PreservesDagger e.functor := fun f => e.fullyFaithfulFunctor.map_preimage _
  have h := unitaryEssSurj e.functor
  obtain ⟨m,t,k,q⟩ := h.exists_monoidal d
  let b := FusionCategory.ofMonoidalEquivalence ℂ e
  let u : UFC B := { b with cstar := inferInstance, unitaryMonoidal := k }
  exact ⟨B,c,u,e,t,inferInstance,inferInstance,e.isEquivalence_functor,q,h⟩

end UnitaryFusionCategory

namespace FusionTable.UnitaryRealization

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d} (P : UnitaryRealization h)

/-- Both universes can be chosen freely without changing the marking or
discarding the unitary structure on the equivalence. -/
theorem exists_resize :
    ∃ (Q : UnitaryRealization.{u,v} h) (e : Q.C ≌ P.C) (_ : e.functor.Monoidal),
      IsUnitaryMonoidalEquivalence e.functor ∧
      ∀ i, SimpleClass.equivOfEquivalence e (Q.labels i) = P.labels i := by
  obtain ⟨D,c,b,e,m,q⟩ := UnitaryFusionCategory.exists_model_in_universes.{u,v} P.C
  let := q.1
  let := q.2.1
  exact ⟨.ofEquivalence P.toRealization e,e,m,q,ofEquivalence_labels P.toRealization e⟩

def resize : UnitaryRealization.{u,v} h := (exists_resize.{u,v} P).choose

theorem resize_labels :
    ∃ (e : (resize.{u,v} P).C ≌ P.C) (_ : e.functor.Monoidal),
      IsUnitaryMonoidalEquivalence e.functor ∧
      ∀ i, SimpleClass.equivOfEquivalence e ((resize.{u,v} P).labels i) = P.labels i :=
  (exists_resize.{u,v} P).choose_spec

end FusionTable.UnitaryRealization

end CatLib
