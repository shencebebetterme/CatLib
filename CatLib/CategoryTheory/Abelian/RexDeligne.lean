/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:28:16 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RexGenerator

/-! # Exterior products commute with right exact functor categories -/

@[expose] public section
noncomputable section
namespace CatLib.RexExterior
open CategoryTheory Limits
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M N E A : Type*} [Category.{v} A]
    [Category.{v} C] [Category.{v} M] [Category.{v} N] [Category.{v} E]
    [Abelian C] [Linear k C] [Abelian M] [Linear k M]
    [Abelian A] [Linear k A] [FiniteAbelianCategory k A]
    [Abelian N] [Linear k N] [Abelian E] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
    (G : E ≌ RightExactLinearFunctor k A M)
local notation "J" => T.tensor.obj
local notation "R" => RightExactLinearFunctor k A N
open ProjectiveEvaluation

variable [FiniteAbelianCategory k C] [FiniteAbelianCategory k M]
    [FiniteAbelianCategory k E] [FiniteAbelianCategory k N] [G.functor.Linear k]
    {U : Type*} [Category.{v} U] [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (S : DeligneTensorProduct.{v,max (v+1) l} k C E U)

/-- The Deligne comparison C ⊠ Rex(A,M) ≃ Rex(A,C ⊠ M) for finite abelian
categories. Its values on exterior pairs are natural in both arguments. -/
theorem comparison :
    ∃ d : U ≌ R, d.functor.Linear k ∧ Nonempty (S.tensor.obj ⋙ d.functor ≅ exterior T G) := by
  let := abelian k A M
  let := abelian k A N
  let := finiteAbelian k A N
  obtain ⟨P,_,p⟩ := FiniteAbelianCategory.exists_projective_separator (C := A) k
  obtain ⟨Z,_,z⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  obtain ⟨X,_,x⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  let q := G.inverse.obj (probe k P Z)
  let : Projective q := (G.symm.map_projective_iff _).mpr (ProjectiveEvaluation.projective k P Z)
  have s : IsSeparator q := (probe_separator k P p z).of_equivalence G.symm
  let e : (G.functor.obj q).obj ≅ (probe k P Z).obj :=
    (rightExactLinear k A M).ι.mapIso (G.counitIso.app _)
  let b : (exterior T G).obj (X,q) ≅ probe k P ((J).obj (X,Z)) :=
    ObjectProperty.isoMk _ (onProbe T G e X)
  let := T.projective X Z
  let : Projective ((pairing T G).obj.obj (X,q)) :=
    Projective.of_iso b.symm (ProjectiveEvaluation.projective k P _)
  have a : IsSeparator ((pairing T G).obj.obj (X,q)) := by
    refine (isSeparator_def _).mpr ?_
    intro V W f g w
    apply (probe_separator k P p (T.isSeparator X Z x z)).def
    intro t
    apply (cancel_epi b.hom).mp
    rw [← Category.assoc,← Category.assoc]
    exact w _
  let : LocallySmall.{v} (R) := ProjectiveEvaluation.locallySmall k P p
  exact S.recognize x s (pairing T G) a (endEquiv T G e X) (endEquiv_tmul T G e X)


universe a m

/-- A linear model for Rex(A,M) with the same hom universe as A and M. -/
theorem model (k : Type l) [Field k] (A : Type a) (M : Type m)
    [Category.{v} A] [Category.{v} M] [Abelian A] [Linear k A] [FiniteAbelianCategory k A]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M] :
    ∃ (D : Type (max a m v)) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear k D)
      (_ : FiniteAbelianCategory k D) (e : D ≌ RightExactLinearFunctor k A M), e.functor.Linear k := by
  let := abelian k A M
  let := finiteAbelian k A M
  obtain ⟨P,_,p⟩ := FiniteAbelianCategory.exists_projective_separator (C := A) k
  let := ProjectiveEvaluation.locallySmall k (N := M) P p
  let e := (ShrinkHoms.equivalence.{v} (RightExactLinearFunctor k A M)).symm
  let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let := linearOfFullyFaithful k e.functor e.fullyFaithfulFunctor
  let := linearFunctor_ofFullyFaithful k e.functor e.fullyFaithfulFunctor
  let : HasFiniteProducts.{v} (ShrinkHoms (RightExactLinearFunctor k A M)) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let := abelianOfEquivalence e.functor
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  exact ⟨_,inferInstance,inferInstance,inferInstance,inferInstance,e,inferInstance⟩

end CatLib.RexExterior
