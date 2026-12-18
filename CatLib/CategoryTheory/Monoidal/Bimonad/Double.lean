/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:02:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coefficients
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Recover

/-! # The double and the coend of a Hopf module category

Bruguières and Virelizier, Theorems 6.1, 6.4, 6.5 and 6.9.
The choice of rigidity on the category of algebras is equivalent to the
Hopf condition by `Bimonad.hopf_iff`.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]

open Limits Functor.OplaxMonoidal
open scoped Centralizer Relative

def unitor (C : Type*) [Category* C] [MonoidalCategory C] :
    𝟭 C ≅ tensorLeft (𝟙_ C) :=
  NatIso.ofComponents (fun X => (λ_ X).symm) (fun f => leftUnitor_inv_naturality f)

variable [RigidCategory C] [RigidCategory T.Algebra]

def moduleCoend (Q : Centralizer T.toFunctor) :
    Universal (𝟭 T.Algebra) (𝟭 T.Algebra) :=
  ((relative Q).lifted (𝟙_ T.Algebra)).pre (unitor _)

theorem moduleCoend_obj (Q : Centralizer T.toFunctor) :
    (moduleCoend Q).obj.A = (Q (𝟙_ C)).obj := rfl

theorem moduleCoend_action (Q : Centralizer T.toFunctor) :
    (moduleCoend Q).obj.a =
      ((relative Q).omega (𝟙_ C)).hom ≫ (relative Q).map (η T.toFunctor) := rfl

def moduleCoend_universal (Q : Centralizer T.toFunctor) :
    IsColimit (moduleCoend Q).cowedge := (moduleCoend Q).isColimit

theorem moduleCoend_exists (Q : Centralizer T.toFunctor) :
    HasCoend (integrand (𝟭 T.Algebra) (𝟭 T.Algebra)) := coend_iff.mp ⟨moduleCoend Q⟩

variable (T) [∀ X, HasCoend (integrand (tensorLeft X) T.toFunctor)]

abbrev fromCoends := relative (T := T) (ofCoends T.toFunctor)

theorem fromCoends_hopf : Hopf (fromCoends T).double := (fromCoends T).double_hopf

def fromCoends_matrix : RMatrix (fromCoends T).double := (fromCoends T).matrix

def fromCoends_isomorphism : IsoCat (Center T.Algebra) (fromCoends T).double.Algebra :=
  (fromCoends T).centerIsomorphism

end CatLib.HopfDouble
