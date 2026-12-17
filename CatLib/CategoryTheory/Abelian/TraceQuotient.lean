/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:27:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceRadical
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.Quotient.Linear

/-! # The nondegenerate trace quotient

Barrett–Westbury, *Spherical categories*, §2, and Etingof–Ostrik,
*On semisimplification of tensor categories*, Proposition 2.4.
The additive construction uses a linear trace with values in any vector space.
The tensor-ideal property is a separate question about the chosen trace.
-/

@[expose] public section
noncomputable section

namespace CatLib.CyclicTrace
open CategoryTheory Limits

section Linear
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V) {X Y : C}

/-- Two maps agree modulo the trace radical when `tr (f ≫ h) = tr (g ≫ h)`
for every return map `h`. -/
def relation : HomRel C :=
  fun {X _} f g => ∀ h, t.tr X (f ≫ h) = t.tr X (g ≫ h)

instance : Congruence t.relation where
  equivalence := {
    refl := fun _ _ => rfl
    symm := fun h a => (h a).symm
    trans := fun h h' a => (h a).trans (h' a) }
  comp_right f h a := by simpa only [Category.assoc] using h (f ≫ a)
  comp_left := by
    intro X Y Z f g g' h a
    rw [Category.assoc, Category.assoc, t.cyclic f, t.cyclic f]
    simpa only [Category.assoc] using h (a ≫ f)

/-- The quotient by the pairing radical, with the same objects as `C`. -/
abbrev Quot := CategoryTheory.Quotient t.relation

/-- The full quotient functor `X ↦ X, f ↦ [f]`. -/
abbrev project : C ⥤ t.Quot := CategoryTheory.Quotient.functor t.relation

/-- Addition preserves the trace relation, by linearity of evaluation against each `u`. -/
theorem add_rel (f g a b : X ⟶ Y) (h : t.relation f g) (h' : t.relation a b) :
    t.relation (f + a) (g + b) := by
  intro u
  rw [Preadditive.add_comp, Preadditive.add_comp, map_add, map_add, h u, h' u]

/-- Scaling maps by `r` scales every pairing by `r`. -/
theorem smul_rel (r : k) {A B : C} (f g : A ⟶ B) (h : t.relation f g) :
    t.relation (r • f) (r • g) := by
  intro u
  rw [Linear.smul_comp, Linear.smul_comp, map_smul, map_smul, h u]

instance : Preadditive t.Quot :=
  CategoryTheory.Quotient.preadditive _ (fun _ _ => t.add_rel)

instance : t.project.Additive where
  map_add := rfl

instance : Linear k t.Quot :=
  CategoryTheory.Quotient.linear k _ (fun r _ _ => t.smul_rel r)

instance : t.project.Linear k where
  map_smul := by intros; rfl

instance [HasFiniteBiproducts C] : HasFiniteBiproducts t.Quot where
  out n := ⟨fun F => by
    change HasBiproduct (t.project.obj ∘ (fun i => (F i).as))
    infer_instance⟩

/-- Equality to zero in the quotient means that every closure `f ≫ g` has zero trace. -/
theorem map_zero_iff (f : X ⟶ Y) : t.project.map f = 0 ↔ f ∈ t.radical X Y := by
  rw [← t.project.map_zero X Y, CategoryTheory.Quotient.functor_map_eq_iff]
  change (∀ g, t.tr X (f ≫ g) = t.tr X (0 ≫ g)) ↔ ∀ g, t.tr X (f ≫ g) = 0
  simp

/-- Evaluate the descended trace on any lift. The value is independent of
the lift by the relation tested against `𝟙 X`. -/
def quotientTrace (X : t.Quot) (f : X ⟶ X) : V :=
  t.tr X.as (t.project.preimage (X := X.as) (Y := X.as) f)

/-- On a projected morphism the quotient trace is `tr [f] = tr f`. -/
@[simp] theorem quotientTrace_map (f : X ⟶ X) :
    t.quotientTrace _ (t.project.map f) = t.tr X f := by
  have h : t.relation (t.project.preimage (t.project.map f)) f :=
    (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp (t.project.map_preimage _)
  change t.tr X (t.project.preimage (t.project.map f)) = _
  simpa only [Category.comp_id] using h (𝟙 X)

/-- The quotient inherits a cyclic linear trace with `tr [f] = tr f`. -/
def descend : CyclicTrace k t.Quot V where
  tr X := {
    toFun := t.quotientTrace X
    map_add' := by
      cases X with
      | mk X =>
        intro f g
        obtain ⟨f,rfl⟩ := t.project.map_surjective (X := X) (Y := X) f
        obtain ⟨g,rfl⟩ := t.project.map_surjective (X := X) (Y := X) g
        change t.quotientTrace (t.project.obj X) _ = t.quotientTrace (t.project.obj X) _ +
          t.quotientTrace (t.project.obj X) _
        rw [← t.project.map_add, quotientTrace_map, map_add, quotientTrace_map, quotientTrace_map]
    map_smul' := by
      cases X with
      | mk X =>
        intro a f
        obtain ⟨f,rfl⟩ := t.project.map_surjective (X := X) (Y := X) f
        change t.quotientTrace (t.project.obj X) (a • t.project.map f) =
          a • t.quotientTrace (t.project.obj X) (t.project.map f)
        rw [← t.project.map_smul, quotientTrace_map, map_smul, quotientTrace_map] }
  cyclic := by
    rintro ⟨X⟩ ⟨Y⟩ f g
    obtain ⟨f,rfl⟩ := t.project.map_surjective (X := X) (Y := Y) f
    obtain ⟨g,rfl⟩ := t.project.map_surjective (X := Y) (Y := X) g
    change t.quotientTrace (t.project.obj X) (t.project.map f ≫ t.project.map g) =
      t.quotientTrace (t.project.obj Y) (t.project.map g ≫ t.project.map f)
    rw [← Functor.map_comp, ← Functor.map_comp, quotientTrace_map, quotientTrace_map, t.cyclic]

/-- The induced pairing is nondegenerate, so vanishing of all traces
`tr (f ≫ g)` in the quotient implies `f = 0`. -/
theorem nondegenerate {A B : t.Quot} (f : A ⟶ B)
    (h : ∀ g : B ⟶ A, t.quotientTrace A (f ≫ g) = 0) : f = 0 := by
  obtain ⟨f, rfl⟩ := t.project.map_surjective (X := A.as) (Y := B.as) f
  rw [t.map_zero_iff]
  intro g
  rw [← t.quotientTrace_map (f ≫ g), Functor.map_comp]
  exact h (t.project.map g)

end Linear

section Abelian
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V) {X Y : C}

/-- The image of a finite-length indecomposable with `tr (𝟙 X) ≠ 0` is simple.
A nonzero arrow into it has a return arrow with invertible composite. -/
theorem simple_project (hX : HasFiniteLength X) (dX : Indecomposable X)
    (nz : t.tr X (𝟙 X) ≠ 0) : Simple (t.project.obj X) where
  mono_isIso_iff_nonzero := by
    rintro ⟨Y⟩ f mono
    obtain ⟨f, rfl⟩ := t.project.map_surjective (X := Y) (Y := X) f
    constructor
    · intro iso zero
      apply nz
      have eq : t.project.map (𝟙 X) = 0 := by
        rw [t.project.map_id, ← IsIso.inv_hom_id (t.project.map f)]
        simp only [zero, comp_zero]
      simpa using (t.map_zero_iff _ |>.mp eq) (𝟙 X)
    · intro ne
      have ex : ∃ g : X ⟶ Y, t.tr X (g ≫ f) ≠ 0 := by
        by_contra! h
        exact ne ((t.map_zero_iff _).mpr fun g => (t.cyclic _ _).trans (h g))
      obtain ⟨g, hg⟩ := ex
      have : IsIso (g ≫ f) := by
        by_contra hn
        exact hg (t.trace_noniso hX dX _ hn)
      let s := t.project.map (inv (g ≫ f) ≫ g)
      have hs : s ≫ t.project.map f = 𝟙 _ := by
        simp only [s, ← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, t.project.map_id]
      exact ⟨s, (cancel_mono (t.project.map f)).mp (by simp [hs]), hs⟩

variable [IsAlgClosed k] [LocallyFinite k C]

/-- An indecomposable maps to zero exactly when its identity has zero trace. -/
theorem isZero_project_iff (dX : Indecomposable X) :
    IsZero (t.project.obj X) ↔ t.tr X (𝟙 X) = 0 := by
  rw [IsZero.iff_id_eq_zero, ← t.project.map_id, t.map_zero_iff,
    t.mem_radical_iff dX (LocallyFinite.finite_length (k := k) X) dX]
  exact or_iff_left (not_not.mpr (inferInstance : IsIso (𝟙 X)))

/-- The projection reflects isomorphisms between surviving indecomposables.
Thus passing to the trace quotient does not identify different simple labels. -/
theorem project_iso_iff (dX : Indecomposable X) (dY : Indecomposable Y)
    (nz : t.tr X (𝟙 X) ≠ 0) :
    Nonempty (t.project.obj X ≅ t.project.obj Y) ↔ Nonempty (X ≅ Y) := by
  refine ⟨fun ⟨e⟩ => ?_, Nonempty.map t.project.mapIso⟩
  obtain ⟨f,hf⟩ := t.project.map_surjective e.hom
  suffices IsIso f from ⟨asIso f⟩
  by_contra noniso
  have hz := (t.map_zero_iff f).mpr ((t.mem_radical_iff dX
    (LocallyFinite.finite_length (k := k) Y) dY f).mpr (.inr noniso))
  rw [hf] at hz
  apply nz
  rw [← t.isZero_project_iff dX, IsZero.iff_id_eq_zero, ← e.hom_inv_id, hz, zero_comp]

end Abelian
end CatLib.CyclicTrace
