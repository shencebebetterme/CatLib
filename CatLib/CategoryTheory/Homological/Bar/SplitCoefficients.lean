/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:50:06 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Coefficients

/-! # Vanishing at a comonad-projective object

GHS Proposition 2.12. The contraction inserts a section next to the
argument. Neither the section nor the comonad needs to be additive.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  {G : C ⥤ C} (ε : G ⟶ 𝟭 C)
open HomologicalComplex

variable {X : C}

/-- Insertion at the innermost copy gives a contraction of the augmented chains. -/
theorem contract_section (s : X ⟶ G.obj X) (hs : s ≫ ε.app X = 𝟙 X) (n : ℕ) :
    (power G (n+1)).map s ≫ d ε (n+1) X +
      (show term G (n+1) X ⟶ term G (n+1) X from d ε n X ≫ (power G n).map s) =
      𝟙 (term G (n+1) X) := by
  rw [d_succ, Preadditive.comp_sub, ← CategoryTheory.Functor.map_comp, hs,
    CategoryTheory.Functor.map_id, natural ε n s, sub_add_cancel]

variable [Abelian D] [IsSplitEpi (ε.app X)]

theorem homology_isZero (E : C ⥤ D) [E.Additive] {n : ℕ} (hn : 0 < n) :
    IsZero (((homologyFunctor D ε n).obj (AdditiveFunctor.of E)).obj X) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let K := (augmented ε X).withCoefficients E
  change IsZero (K.homology (n+1))
  rw [← exactAt_iff_isZero_homology, exactAt_iff' _ (n+1+1) _ n (by simp) (by simp)]
  let s : X ⟶ G.obj X := section_ (ε.app X)
  apply exact_of_contract (U := 𝟭 D) (K.sc' (n+1+1) (n+1) n)
    (E.map ((power G (n+1+1)).map s))
    (E.map ((power G (n+1)).map s))
  have h := congrArg E.map (contract_section ε s (IsSplitEpi.id _) (n+1))
  rw [E.map_add, E.map_comp, E.map_comp, E.map_id] at h
  simp only [K, Augmented.withCoefficients, sc', shortComplexFunctor',
    CategoryTheory.Functor.id_map,
    CategoryTheory.Functor.mapHomologicalComplex_obj_d, ChainComplex.of_d]
  exact h

theorem cohomology_isZero (F : Cᵒᵖ ⥤ D) [F.Additive] {n : ℕ} (hn : 0 < n) :
    IsZero (((cohomologyFunctor D ε n).obj (AdditiveFunctor.of F)).obj (Opposite.op X)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let K := (augmented ε X).withCoefficientsOp F
  change IsZero (K.homology (n+1))
  rw [← exactAt_iff_isZero_homology, exactAt_iff' _ n _ (n+1+1) (by simp) (by simp)]
  let s : X ⟶ G.obj X := section_ (ε.app X)
  apply exact_of_contract (U := 𝟭 D) (K.sc' n (n+1) (n+1+1))
    (F.map ((power G (n+1)).map s).op)
    (F.map ((power G (n+1+1)).map s).op)
  have h := congrArg (fun f => F.map (Quiver.Hom.op f))
    (contract_section ε s (IsSplitEpi.id _) (n+1))
  dsimp only at h
  rw [op_add, op_comp, op_comp, op_id, F.map_add, F.map_comp, F.map_comp, F.map_id,
    add_comm (_ ≫ _) (_ ≫ _)] at h
  simp only [K, Augmented.withCoefficientsOp, sc', shortComplexFunctor',
    CategoryTheory.Functor.id_map,
    CategoryTheory.Functor.mapHomologicalComplex_obj_d, HomologicalComplex.op_d,
    ChainComplex.of_d]
  exact h

end CatLib.Bar
