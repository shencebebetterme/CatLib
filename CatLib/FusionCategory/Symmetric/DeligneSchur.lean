/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:35:54 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.GlobalSplitting
public import CatLib.TensorCategory.Tannaka.GroundBraiding
public import CatLib.TensorCategory.Tannaka.SuperDescent
public import CatLib.TensorCategory.Tannaka.SuperTannakian

/-! # Deligne's theorem for Schur-finite symmetric tensor categories

A nontrivial relation among permutation operators suffices to split
each object after extension of scalars. The generic comparison then
gives compatible bases for descent to the original algebraically closed
field, even for infinitely many objects. The uniqueness theorem for
super fiber functors needs no growth restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open TensorPermutation Tannaka

section Existence

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Type u} [SmallCategory A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A]
    [IsTensorCategory k A] [SymmetricCategory A]

/-- A nonzero permutation relation for each object implies the existence
of a super fiber functor over `k`. -/
theorem isSuperTannakian_of_relations (h : ∀ X : A, ∃ n, HasRelation k X n) :
    IsSuperTannakian k A := by
  choose d hd using h
  obtain ⟨K,field,alg,closed,F,m,z,hF⟩ := SplittingTarget.specialize_closed k d
    (fun r => (SplittingTarget.stage k d hd r).some)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Simple (𝟙_ A) := RingCategory.simpleUnit k
  obtain ⟨D⟩ := hF.groundBasis
  exact ⟨D.functor,D.monoidal,D.involution hF.square,D.superFiberFunctor hF⟩

/-- EGNO Theorem 9.11.5, existence. A vanishing invariant Schur functor
for a nonzero representation suffices, in particular the irreducible
representation of any partition. -/
theorem isSuperTannakian_of_zero_schurPoints
    (h : ∀ X : A, ∃ (n : ℕ) (W : Type v) (_ : AddCommGroup W) (_ : Module k W)
      (_ : Nontrivial W) (π : Representation k (Equiv.Perm (Fin n)) W),
      ∀ Y : A, ∀ t : schurPoints k π X Y, t = 0) :
    IsSuperTannakian k A := by
  apply isSuperTannakian_of_relations k
  intro X
  obtain ⟨n,W,group,mod,nonzero,π,v⟩ := h X
  exact ⟨n,relation_of_zero_schurPoints k π X v⟩

/-- EGNO Theorem 9.11.4, existence for subexponential tensor growth. -/
theorem HasSubexponentialGrowth.isSuperTannakian (h : HasSubexponentialGrowth A) :
    IsSuperTannakian k A :=
  isSuperTannakian_of_relations k (h.exists_relation k)

end Existence

variable (k : Type u) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    {A : Type*} [Category* A] [EssentiallySmall.{u} A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [RightRigidCategory A] [SymmetricCategory A]

/-- The uniqueness clause in EGNO 9.11.4–5. There is a choice of
super fiber functor with an even tensor isomorphism to every other one. -/
theorem IsSuperTannakian.exists_unique_fiber (h : IsSuperTannakian k A) :
    ∃ (F : A ⥤ ModuleCat.{u} k) (_ : F.Monoidal) (z : TensorAut F),
      IsSuperFiberFunctor F z ∧
      ∀ (G : A ⥤ ModuleCat.{u} k) [G.Monoidal] (t : TensorAut G), IsSuperFiberFunctor G t →
        ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
          z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X := by
  obtain ⟨F,m,z,hF⟩ := h
  exact ⟨F,m,z,hF,fun _ _ _ hG => hF.exists_evenIso_of_essentiallySmall hG⟩

end CatLib
