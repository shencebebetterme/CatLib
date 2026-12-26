/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Fusion
public import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Twist
public import Canon.Other.Proofs.Lemmas.Category.MuegerCentre

@[expose] public section
/-! # Modularity of the centre of a spherical fusion category -/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon.DrinfeldCenter

universe w v u

/-- With the ribbon structure of the centre, the pivotal structure of the twist is the inherited
one. -/
theorem ribbonCategory_pivotalCategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] [IsSpherical C]
    (h : IsNondegenerateSpherical C) :
    (letI := ribbonCategory h; RibbonCategory.pivotalCategory) =
      (pivotalCategory : PivotalCategory (DrinfeldCenter C)) := by
  let := ribbonCategory h
  have : ∀ {P Q : PivotalCategory (DrinfeldCenter C)}, P.pivotalIso = Q.pivotalIso → P = Q := by
    rintro ⟨p, _, _⟩ ⟨q, _, _⟩ rfl
    rfl
  exact this (funext fun X => Iso.ext (balancing_comp_drinfeldMorphism X))

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (DrinfeldCenter C)]

include k in
/-- The Müger centre of the centre is trivial. -/
theorem hasTrivialMuegerCentre : HasTrivialMuegerCentre (DrinfeldCenter C) := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  have := simple_unit k (C := DrinfeldCenter C)
  obtain ⟨u, e, -, hI⟩ := exists_isInduced_rep (k := k) (C := C)
  refine hasTrivialMuegerCentre_of_simple fun W _ hW => ?_
  obtain ⟨hhom, n, a, v, htot⟩ := exists_total_of_muegerCentre hI W hW
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_nonzero W (hom_ext ?_)
    change 𝟙 W.1 = 0
    rw [← htot]
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, comp_zero]
  obtain ⟨f, hf⟩ := hhom (v j)
  have : IsIso f := isIso_of_hom_simple fun h => hj (by rw [← hf, h]; rfl)
  exact ⟨(asIso f).symm⟩

end Canon.DrinfeldCenter
