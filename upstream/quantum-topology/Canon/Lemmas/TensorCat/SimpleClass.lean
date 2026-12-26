/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.FusionMultiplicity
public import Canon.TensorCat.Simples

@[expose] public section
/-! # Isomorphism classes of simple objects: representatives and sums -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

namespace SimpleClass

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The chosen representative of the class of a simple object `X` is isomorphic to `X`. -/
theorem nonempty_out_mk_iso (X : C) [Simple X] : Nonempty ((mk X).out ≅ X) :=
  Quotient.exact (Quotient.out_eq (mk X))

/-- The class of the chosen representative of a class is that class. -/
@[simp]
theorem mk_out (a : SimpleClass C) : mk a.out = a :=
  Quotient.out_eq a

/-- Two simple objects have the same class if and only if they are isomorphic. -/
theorem mk_eq_mk_iff (X Y : C) [Simple X] [Simple Y] : mk X = mk Y ↔ Nonempty (X ≅ Y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Classes whose chosen representatives are isomorphic are equal. -/
theorem eq_of_nonempty_out_iso {a b : SimpleClass C} (h : Nonempty (a.out ≅ b.out)) : a = b := by
  rw [← mk_out a, ← mk_out b]
  exact (mk_eq_mk_iff _ _).mpr h

/-- Every simple object is isomorphic to the chosen representative of some class. -/
theorem exists_nonempty_iso_out (X : C) (_hX : Simple X) :
    ∃ a : SimpleClass C, Nonempty (X ≅ a.out) :=
  ⟨mk X, ⟨(nonempty_out_mk_iso X).some.symm⟩⟩

end SimpleClass

section Finite

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite linear abelian category has finitely many isomorphism classes of simple
objects. -/
theorem SimpleClass.finite_of_isFiniteAbelian [IsFiniteAbelian k C] : Finite (SimpleClass C) := by
  obtain ⟨n, S, hS, h⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  have : Function.Surjective (fun i : Fin n => @SimpleClass.mk C _ _ (S i) (hS i)) := by
    intro a
    obtain ⟨i, ⟨e⟩⟩ := h a.out inferInstance
    refine ⟨i, ?_⟩
    have := hS i
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨e.symm⟩
  exact Finite.of_surjective _ this

end Finite

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [Fintype (SimpleClass C)]

end Sum

end TensorCat
