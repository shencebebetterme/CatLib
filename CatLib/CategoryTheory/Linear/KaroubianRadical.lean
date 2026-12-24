/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:00:49 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceQuotient
public import CatLib.CategoryTheory.Linear.IndecomposableResolution

/-! # Cyclic trace radicals in Karoubian categories

Etingof–Ostrik, Theorem 2.6. The indecomposable endomorphism algebra is
local. Vanishing on nilpotents then makes the radical test depend only on
isomorphisms and vanishing of the identity trace. In particular, two traces
with the same vanishing dimensions have the same radical.
-/

@[expose] public section
namespace CatLib.CyclicTrace
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {k C V : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
  [AddCommGroup V] [Module k V] (t : CyclicTrace k C V) {X Y : C}

/-- Condition (1) in the Karoubian trace test. -/
def KillsNilpotents : Prop := ∀ ⦃X : C⦄ (f : End X), IsNilpotent f → t.tr X f.asHom = 0

variable [HasBinaryBiproducts C] [IsIdempotentComplete C]
    [∀ X : C, FiniteDimensional k (X ⟶ X)] (ht : t.KillsNilpotents)
include ht

theorem trace_noniso_karoubian (i : Indecomposable X) (f : X ⟶ X) (nf : ¬ IsIso f) :
    t.tr X f = 0 := by
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  exact ht (End.of f) ((unit_or_nilpotent k i _).resolve_left fun u =>
    nf ((isUnit_iff_isIso _).mp u))

variable [IsAlgClosed k]

theorem trace_scalar_karoubian (i : Indecomposable X) (f : X ⟶ X) :
    ∃ a : k, t.tr X f = a • t.tr X (𝟙 X) := by
  have : Nontrivial (X ⟶ X) := nontrivial_of_ne _ _ (mt (IsZero.iff_id_eq_zero X).mpr i.1)
  have : Nontrivial (End X) := (End.homEquiv (X := X)).nontrivial
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨a, ha⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k (End.of f)
  rw [spectrum.mem_iff, IsUnit.sub_iff, isUnit_iff_isIso, Algebra.algebraMap_eq_smul_one,
    End.sub_asHom, End.smul_asHom, End.one_asHom] at ha
  have h := t.trace_noniso_karoubian ht i (f - a • 𝟙 X) ha
  rw [map_sub, map_smul, sub_eq_zero] at h
  exact ⟨a,h⟩

/-- An entry survives precisely when it is an isomorphism to an
indecomposable with nonzero identity trace. -/
theorem mem_radical_karoubian (i : Indecomposable X) (j : Indecomposable Y) (f : X ⟶ Y) :
    f ∈ t.radical X Y ↔ t.tr Y (𝟙 Y) = 0 ∨ ¬ IsIso f := by
  constructor
  · intro h
    by_cases u : IsIso f
    · exact .inl (by simpa using (t.cyclic f (inv f)).symm.trans (h (inv f)))
    exact .inr u
  intro h g
  rw [t.cyclic]
  rcases h with z | nf
  · obtain ⟨a,e⟩ := t.trace_scalar_karoubian ht j (g ≫ f)
    rw [e, z, smul_zero]
  apply t.trace_noniso_karoubian ht j
  intro iso
  have ne : f ≠ 0 := by
    intro z
    apply j.1
    rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (g ≫ f)]
    simp only [z, comp_zero]
  exact nf (iso_of_right_inverse i f ne (inv (g ≫ f) ≫ g) (by simp))

/-- The entrywise criterion for arbitrary finite splittings of the two
objects through indecomposables. -/
theorem radical_entries {I J : Type*} [Fintype I] [Fintype J]
    {A : I → C} {B : J → C} (a : ∀ i, Indecomposable (A i)) (b : ∀ j, Indecomposable (B j))
    (u : ∀ i, A i ⟶ X) (p : ∀ i, X ⟶ A i) (hX : ∑ i, p i ≫ u i = 𝟙 X)
    (v : ∀ j, B j ⟶ Y) (q : ∀ j, Y ⟶ B j) (hY : ∑ j, q j ≫ v j = 𝟙 Y) (f : X ⟶ Y) :
    f ∈ t.radical X Y ↔ ∀ i j, t.tr (B j) (𝟙 _) = 0 ∨ ¬ IsIso (u i ≫ f ≫ q j) := by
  rw [t.mem_radical_iff_components u p hX v q hY]
  simp only [t.mem_radical_karoubian ht (a _) (b _)]

/-- Simultaneous vanishing on indecomposable identities suffices for
equality of the two radicals. Values of the traces may differ. -/
theorem radical_eq_of_dimensions {W : Type*} [AddCommGroup W] [Module k W]
    (s : CyclicTrace k C W) (hs : s.KillsNilpotents)
    (h : ∀ X : C, Indecomposable X → (t.tr X (𝟙 X) = 0 ↔ s.tr X (𝟙 X) = 0))
    (X Y : C) : t.radical X Y = s.radical X Y := by
  obtain ⟨I,_,A,a,u,p,hX⟩ := indecomposable_resolution k X
  obtain ⟨J,_,B,b,v,q,hY⟩ := indecomposable_resolution k Y
  ext f
  rw [t.radical_entries ht a b u p hX v q hY, s.radical_entries hs a b u p hX v q hY]
  simp only [h _ (b _)]

end CatLib.CyclicTrace
