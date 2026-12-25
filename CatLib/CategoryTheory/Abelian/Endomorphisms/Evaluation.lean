/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:05:49 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # The evaluation homomorphism for natural endomorphisms

Davydov, *Twisting of monoidal structures*, Proposition 1. The image
always lies in the centralizer. This part uses only linearity of the
target category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D]
  [Preadditive D] [Linear k D]

variable (H : C ⥤ D) (P : C)

/-- Endomorphisms commuting with the image of `End P`. -/
abbrev commutant : Subalgebra k (End (H.obj P)) :=
  Subalgebra.centralizer k (Set.range fun f : P ⟶ P => End.of (H.map f))

theorem mem_commutant (a : End (H.obj P)) :
    a ∈ commutant k H P ↔ ∀ f : P ⟶ P, H.map f ≫ a.asHom = a.asHom ≫ H.map f := by
  rw [commutant, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h f
    exact congrArg End.asHom (h _ ⟨f, rfl⟩).symm
  · rintro h _ ⟨f, rfl⟩
    exact End.ext (h f).symm

/-- The algebra map `γ ↦ γ.app P` with the exact codomain of Proposition 1. -/
def evaluation : End H →ₐ[k] commutant k H P where
  toFun t := ⟨End.of (t.asHom.app P), (mem_commutant k H P _).mpr (fun f => t.asHom.naturality f)⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' r := by
    apply Subtype.ext
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

@[simp]
theorem evaluation_apply (t : End H) :
    (evaluation k H P t).val.asHom = t.asHom.app P := rfl

/-- Extending intertwiners at one object, with no exactness built into
the definition. -/
def Extends (P : C) (H J : C ⥤ D) : Prop :=
  ∀ a : H.obj P ⟶ J.obj P, (∀ f : P ⟶ P, H.map f ≫ a = a ≫ J.map f) →
    ∃! t : H ⟶ J, t.app P = a

theorem evaluation_bijective_iff :
    Function.Bijective (evaluation k H P) ↔ Extends P H H := by
  constructor
  · intro h a ha
    let x : commutant k H P := ⟨End.of a, (mem_commutant k H P _).mpr ha⟩
    obtain ⟨t, ht⟩ := h.surjective x
    refine ⟨t.asHom, congrArg (fun z => z.val.asHom) ht, ?_⟩
    intro s hs
    exact congrArg End.asHom (h.injective (a₁ := End.of s) ((Subtype.ext (End.ext hs)).trans ht.symm))
  · intro h
    constructor
    · intro t s e
      apply End.ext
      have a := (evaluation k H P t).property
      exact (h _ ((mem_commutant k H P _).mp a)).unique rfl
        (congrArg (fun z => z.val.asHom) e.symm)
    · intro a
      obtain ⟨t, ht, _⟩ := h a.val.asHom ((mem_commutant k H P _).mp a.property)
      exact ⟨End.of t, Subtype.ext (End.ext ht)⟩

/-- Evaluation as an isomorphism of algebras. -/
def ofExtension (h : Extends P H H) : End H ≃ₐ[k] commutant k H P :=
  AlgEquiv.ofBijective _ ((evaluation_bijective_iff k H P).mpr h)

theorem ofExtension_apply (h : Extends P H H) (t : End H) :
    (ofExtension k H P h t).val.asHom = t.asHom.app P := rfl

end CatLib.Endomorphisms
