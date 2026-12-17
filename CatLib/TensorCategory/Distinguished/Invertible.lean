/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:13:58 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.Basic
public import CatLib.TensorCategory.Distinguished.Dimension

/-! # The distinguished object is invertible (EGNO 6.4.1) -/

@[expose] public section
namespace CatLib.IsDistinguishedObject

open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {D : C} (hD : IsDistinguishedObject D)
include hD

/-- The two tensor adjunctions turn the distinguished multiplicity into EGNO (6.2). -/
theorem finrank_hom_dual (P X : C) [Projective P] :
    Module.finrank k ((Pᘁ : C) ⟶ X) = Module.finrank k (P ⟶ D ⊗ (Xᘁ : C)) :=
  dual_rank_of_projective_ranks k (fun T _ => hD.finrank_hom k T) P X

/-- The distinguished simple of a finite tensor category is invertible. -/
theorem isTensorInvertible : IsTensorInvertible D :=
  invertible_of_projective_ranks k (fun T _ => hD.finrank_hom k T) hD.1

end CatLib.IsDistinguishedObject
