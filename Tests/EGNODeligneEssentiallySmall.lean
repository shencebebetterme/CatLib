/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:40:37 +08:00
-/
import CatLib.FusionCategory.Symmetric.DeligneEssentiallySmall

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.Tannaka TensorPermutation

universe v u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Type*} [Category* A] [EssentiallySmall.{u} A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A]
    [IsTensorCategory k A] [SymmetricCategory A]

example (h : ∀ X : A, ∃ (n : ℕ) (W : Type v) (_ : AddCommGroup W) (_ : Module k W)
      (_ : Nontrivial W) (π : Representation k (Equiv.Perm (Fin n)) W),
      ∀ Y : A, ∀ t : schurPoints k π X Y, t = 0) :
    IsSuperTannakian k A := isSuperTannakian_of_schurFinite k h

example (h : HasSubexponentialGrowth A) :
    ∃ (F : A ⥤ ModuleCat.{u} k) (_ : F.Monoidal) (z : TensorAut F),
      IsSuperFiberFunctor F z ∧
      ∀ (G : A ⥤ ModuleCat.{u} k) [G.Monoidal] (t : TensorAut G), IsSuperFiberFunctor G t →
        ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
          z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X :=
  IsSuperTannakian.exists_unique_fiber k (h.isSuperTannakian_of_essentiallySmall k)

#print axioms Tannaka.pullAut
#print axioms IsSuperTannakian.pullback
#print axioms isSuperTannakian_of_relations_of_essentiallySmall
#print axioms isSuperTannakian_of_schurFinite
#print axioms HasSubexponentialGrowth.isSuperTannakian_of_essentiallySmall
#print axioms IsSuperTannakian.exists_unique_fiber
#print axioms Tannaka.IsSuperFiberFunctor.exists_evenIso_of_essentiallySmall
