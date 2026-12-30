/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:52:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.FusionCategory.Deformation.AssociatorExtraction
public import CatLib.FusionCategory.Deformation.AssociatorAlgebra

/-! # Reconstruction for a prescribed multiplication table

A labelling of the simples of a split fusion category `C` with the given
structure constants produces a point of the associator scheme. Its graded
category is linearly monoidally equivalent to `C`, sending each homogeneous
line to the labelled simple. No restriction on multiplicities is used.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory

variable {I : Type z} {M : Type} {k : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} {C : Type*} [Category.{z} C] [FusionCategory k C]

namespace Presentation
variable (P : N.Presentation k C)

/-- Recover the original labelled equivalence from the normalized
associator, with tensor comparison supplied by the normalized presentation. -/
def realization : P.recoupling.Space ≌ C := P.equivalence

instance realization_linear : P.realization.functor.Linear k := P.linear

set_option backward.isDefEq.respectTransparency false in
instance realization_monoidal : P.realization.functor.Monoidal := by
  let := P.normalized.monoidalCategory
  let J : P.recoupling.Space ≌ GradedVec k I := CategoryTheory.Equivalence.refl
  have hJ : Nonempty J.functor.Monoidal := by
    refine nonempty_monoidal_of_associativity J.functor (Iso.refl _)
      (fun X Y => Iso.refl _) ?_ ?_
    · intro X Y X' Y' f g
      change N.tensorHom f g ≫ 𝟙 _ = 𝟙 _ ≫ N.tensorHom f g
      rw [Category.comp_id,Category.id_comp]
    · intro X Y Z
      change N.tensorHom (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫ assocHom P.recoupling X Y Z =
        (P.normalized.associator X Y Z).hom ≫ N.tensorHom (𝟙 _) (𝟙 _) ≫ 𝟙 _
      simp [tensorHom_id,P.recoupling_assocHom]
  let := hJ.some
  let := P.normalized.monoidalFunctor
  let m : (J.functor ⋙ P.normalized.equivalence.functor).Monoidal := inferInstance
  exact m

end Presentation

variable (N k) (e : I ≃ SimpleClass C) (split : IsSplit k C)
    (hmul : ∀ a b c : I, fusionMultiplicity k (e a).rep (e b).rep (e c).rep =
      Fintype.card {i : M // N.allows a b c i})

include split hmul in
/-- Every split fusion category with the specified fusion coefficients is
realized by an actual recoupling, respecting the labelling of simple objects. -/
theorem exists_recoupling_of_multiplicities :
    ∃ (A : N.Recoupling k) (E : A.Space ≌ C), E.functor.Linear k ∧
      Nonempty E.functor.Monoidal ∧
      ∀ i : I, Nonempty (E.functor.obj (GradedVec.line k i) ≅ (e i).rep) := by
  let P := N.presentationOfMultiplicities k e split hmul
  exact ⟨P.recoupling,P.realization,inferInstance,⟨inferInstance⟩,fun i =>
    ⟨N.presentationOfSimplesLineIso k e split (N.unit_eq_of_multiplicities k e hmul) hmul i⟩⟩

include split hmul in
/-- The finitely presented affine scheme accounts for every split categorification of
the table. The point `x` supplies the category `(N.associatorAlgebraEquiv k k x).Space`. -/
theorem exists_associatorPoint_of_multiplicities :
    ∃ (x : N.AssociatorAlgebra k →ₐ[k] k)
      (E : (N.associatorAlgebraEquiv k k x).Space ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ i : I, Nonempty (E.functor.obj (GradedVec.line k i) ≅ (e i).rep) := by
  obtain ⟨A,E,hE⟩ := N.exists_recoupling_of_multiplicities k e split hmul
  obtain ⟨x,rfl⟩ := (N.associatorAlgebraEquiv k k).surjective A
  exact ⟨x,E,hE⟩

end CatLib.FusionMultiplicity.Rules
