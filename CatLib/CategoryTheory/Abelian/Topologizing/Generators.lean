/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:29:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Regroup
public import CatLib.CategoryTheory.Linear.Generators.Comparison
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Homogeneous objects are direct sum generators -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

structure Piece (P : ι → Topologizing M) where
  index : ι
  obj : M
  mem : (P index).obj obj

def piece (P : ι → Topologizing M) (a : Piece P) := a.obj

namespace Decomposition
variable (D : Decomposition P)
include D

theorem disjoint {i j : ι} (p : (P i).obj X) (q : (P j).obj Y) (n : i ≠ j)
    (f : X ⟶ Y) : f = 0 :=
  (D.separated n).zero f p ⟨_,q,f,𝟙 _,comp_id _⟩

theorem split (i : ι) (X : M) :
    ∃ A, (P i).obj A ∧ ∃ (p : X ⟶ A) (j : A ⟶ X),
      j ≫ p = 𝟙 A ∧ p ≫ j = (D.π i).app X := by
  obtain ⟨A,j,p,e,w⟩ := IsIdempotentComplete.idempotents_split X _ (D.idem i X)
  refine ⟨A,(D.grade i A).mp ?_,p,j,e,w⟩
  have : Mono j := mono_of_mono_fac e
  apply (cancel_mono j).mp
  erw [← (D.π i).naturality j,← w,← assoc,e,id_comp]

theorem generates : SumGenerators.Generates (piece P) := by
  intro X
  obtain ⟨s,e⟩ := D.sum X
  let t := (Fintype.equivFin s).symm
  choose A p r j ir ri using fun i => D.split (t i).val X
  refine ⟨⟨_,fun i => ⟨(t i).val,A i,p i⟩,r,j,?_,ir,?_⟩⟩
  · simp only [ri]
    exact (Equiv.sum_comp t (fun i => (D.π i.val).app X)).trans
      ((Finset.sum_attach s (fun i => (D.π i).app X)).trans e)
  · intro i k h
    exact D.disjoint (p i) (p k) (fun a => h (t.injective (Subtype.ext a))) _

end Decomposition
end CatLib.Topologizing
