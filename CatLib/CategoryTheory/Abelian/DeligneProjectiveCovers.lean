/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:39:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSimple
public import CatLib.CategoryTheory.Abelian.DeligneSemisimpleTarget
public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # Projective covers in a finite Deligne tensor product

Over an algebraically closed field the simple classes are indexed by pairs.
The exterior product of the corresponding indecomposable projectives is
projective and has the same maps to simples as a cover of the pair.
Neither argument requires semisimplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe v l
variable {k : Type l} [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    [FiniteAbelianCategory k C] [FiniteAbelianCategory k D] [FiniteAbelianCategory k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => T.tensor.obj

/-- Classify the simples of a finite Deligne product by pairs of simple classes. -/
def exteriorSimpleEquiv : SimpleClass C × SimpleClass D ≃ SimpleClass E := by
  letI (i : SimpleClass C) (j : SimpleClass D) :
      Simple ((J).obj (i.rep, j.rep)) := T.simple_pair (split_of_isAlgClosed C k) _ _
  refine Equiv.ofBijective (fun p => SimpleClass.of ((J).obj (p.1.rep,p.2.rep))) ⟨?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨a,b⟩ h
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
    have dim := T.simpleExterior_hom_finrank i a j b
    rw [← (Linear.homCongr k (Iso.refl _) e).finrank_eq,
      T.simpleExterior_hom_finrank] at dim
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp_all
  · intro z
    obtain ⟨X,Y,hX,hY,⟨e⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed C k) z.rep
    refine ⟨(SimpleClass.of X, SimpleClass.of Y), ?_⟩
    apply Eq.trans _ z.of_rep
    exact SimpleClass.of_eq_iff.mpr ⟨(J).mapIso
      ((SimpleClass.repOfIso X).prod (SimpleClass.repOfIso Y)) ≪≫ e⟩

/-- The chosen representative is isomorphic to the actual exterior pair. -/
def exteriorSimpleRepIso (p : SimpleClass C × SimpleClass D) :
    (T.exteriorSimpleEquiv p).rep ≅ (J).obj (p.1.rep,p.2.rep) := by
  have := T.simple_pair (split_of_isAlgClosed C k) p.1.rep p.2.rep
  exact SimpleClass.repOfIso _

/-- The projective cover of an exterior simple is the exterior product of the
two projective covers, up to isomorphism and for arbitrary choices of covers. -/
def exteriorProjectiveCoverIso (A : SimpleProjectiveCovers C) (B : SimpleProjectiveCovers D)
    (P : SimpleProjectiveCovers E) (p : SimpleClass C × SimpleClass D) :
    P.obj (T.exteriorSimpleEquiv p) ≅ (J).obj (A.obj p.1,B.obj p.2) := by
  have := T.projective (A.obj p.1) (B.obj p.2)
  refine Classical.choice (projective_iso_of_finrank_hom_simple k _ _ ?_)
  intro z
  obtain ⟨q, rfl⟩ := T.exteriorSimpleEquiv.surjective z
  rw [P.finrank_hom_rep k (split_of_isAlgClosed E k),
    (Linear.homCongr k (Iso.refl _) (T.exteriorSimpleRepIso q)).finrank_eq,
    ← (T.exteriorHomEquiv _ _ _ _).finrank_eq, Module.finrank_tensorProduct,
    A.finrank_hom_rep k (split_of_isAlgClosed C k), B.finrank_hom_rep k (split_of_isAlgClosed D k),
    Equiv.apply_eq_iff_eq]
  rw [Prod.ext_iff]
  split_ifs <;> simp_all

end CatLib.DeligneTensorProduct
