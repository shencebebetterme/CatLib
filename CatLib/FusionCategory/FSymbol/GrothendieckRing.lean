/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Grothendieck ring of a semisimple multitensor category and realisations of
multiplicity-free fusion rules.

The first part is about classes of simple objects: the class of an object determines the
dimensions of the morphism spaces from the simple objects, so simple objects with the same class
are isomorphic and the classes of pairwise non-isomorphic simple objects are linearly
independent. The second part: a based ring isomorphism from a ring with multiplicity-free
fusion rules as its structure constants onto the Grothendieck ring yields a unital generating
realisation of the rules, and conversely.
-/
public import CatLib.FusionCategory.FSymbol.Fusion
public import CatLib.FusionCategory.FSymbol.OfSimples
public import CatLib.TensorCategory.Grothendieck.Multiplicity
public import CatLib.TensorCategory.Grothendieck.SimpleSpan
public import CatLib.TensorCategory.Functor.Equivalence.Laws

@[expose] public section
open CatLib
namespace CatLib.GrothendieckRing

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u uS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [hC : AdmitsMultitensor k C] [HasSimpleBiproducts C]

section Family

variable {S : Type uS} [DecidableEq S] (X : S → C) [∀ s, Simple (X s)]
  (o : HomOrthogonal X) (hc : ∀ Y : C, Simple Y → ∃ s, Nonempty (Y ≅ X s))

omit [HasSimpleBiproducts C] in
include o in
/-- The morphism spaces between the members of a Hom-orthogonal family of simple objects. -/
theorem finrank_hom_of_simple_family (s t : S) :
    Module.finrank k (X s ⟶ X t) = if s = t then 1 else 0 :=
  finrank_hom_family o (fun s f => FSymbol.exists_eq_smul_id_of_simple (X s) f)
    (fun s => id_nonzero (X s)) s t

include o hc in
/-- The class of an object is the combination of the classes of the simple objects with the
dimensions of the morphism spaces as coefficients. -/
theorem mk_eq_sum_finrank_zsmul [Fintype S] (Y : C) :
    of Y = ∑ s, (Module.finrank k (X s ⟶ Y) : ℤ) • of (X s) := by
  let := AdmitsLocallyFinite.toAbelian k C
  let e := Fintype.equivFin S
  have hS : ∀ Z : C, Simple Z → ∃ i, Nonempty (Z ≅ X (e.symm i)) := fun Z hZ => by
    obtain ⟨s, hs⟩ := hc Z hZ
    exact ⟨e s, by simpa using hs⟩
  obtain ⟨c, hc'⟩ := exists_mk_eq_sum_nsmul (fun i => X (e.symm i)) hS
    (AdmitsLocallyFinite.hasFiniteLength (k := k) Y)
  have h2 : of Y = ∑ s, ((c (e s) : ℕ) : ℤ) • of (X s) := by
    rw [hc', ← Equiv.sum_comp e]
    simp
  rw [h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (X t)
  have h3 := congrArg m h2
  simp only [map_sum, map_zsmul, hm, finrank_hom_of_simple_family X o] at h3
  rw [h3]
  simp

end Family

end CatLib.GrothendieckRing
