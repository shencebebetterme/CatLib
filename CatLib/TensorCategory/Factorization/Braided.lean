/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:53:49 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Criterion
public import CatLib.CategoryTheory.Monoidal.DeligneMonoidalDescent
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic

/-! # Ordered multiplication into a braided finite tensor category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A C : Type*} {B : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

variable [BraidedCategory B] (a : Exact (k := k) i j)
include a

/-- Basak–Gelaki 3.13(6). The Deligne equivalence has tensor comparison
given by the middle crossing, with a monoidal exterior isomorphism. -/
theorem tensor_equivalence {E : Type (u+1)} [Category.{u} E] [FiniteTensorCategory k E]
    (T : DeligneTensorProduct.{u,u+1} k A C E) [T.tensor.obj.Monoidal] :
    ∃ (e : E ≌ B) (_ : e.functor.Linear k) (_ : e.functor.Monoidal)
      (w : T.tensor.obj ⋙ e.functor ≅ i.prod j ⋙ tensor B), w.hom.IsMonoidal := by
  let H := multiplication k i j
  let F := (T.lift H).obj
  let := lift_equivalence T a.matching
  let : F.Linear k := (T.lift H).property.2
  let : PreservesFiniteColimits F := (T.lift H).property.1
  let G := i.prod j ⋙ tensor B
  let w : T.tensor.obj ⋙ F ≅ G := T.liftIso H
  exact ⟨F.asEquivalence,inferInstanceAs (F.Linear k),T.monoidalOfExterior F G w,w,
    T.monoidalOfExterior_isMonoidal F G w⟩

/-- The two factors projectively centralize each other. -/
theorem projective_crossing (X : A) (Y : C) :
    ProjectivelyCentralizes k (i.obj X) (j.obj Y) := by
  intro U V _ _ f g _ _
  obtain ⟨P,⟨p⟩⟩ := IsTensorFunctor.essImage_of_mono k i f
  obtain ⟨Q,⟨q⟩⟩ := IsTensorFunctor.essImage_of_mono k j g
  let := Simple.of_iso p
  let := Simple.of_iso q
  let := TensorFunctor.limits k (F := i)
  let := TensorFunctor.limits k (F := j)
  let := i.simple_of_simple_obj P
  let := j.simple_of_simple_obj Q
  let := simple_pair a.disjoint a.exact P Q
  let := Simple.of_iso (tensorIso p q).symm
  obtain ⟨c,e⟩ := endomorphism_simple_eq_smul_id k (doubleBraiding U V).hom
  have nz : c ≠ 0 := by
    intro z
    rw [z, zero_smul] at e
    exact id_nonzero (U ⊗ V) (by rw [← (doubleBraiding U V).hom_inv_id, ← e, zero_comp])
  exact ⟨Units.mk0 c nz, e.symm⟩

end FiniteFactorization
end CatLib
