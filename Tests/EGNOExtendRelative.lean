/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:02:18 +08:00
-/
import CatLib.TensorCategory.Center.ExtendRelative

/-! The extension step for EGNO 7.17.6. -/

open CategoryTheory MonoidalCategory CatLib

#check SimpleProjectiveCovers.exists_extension_of_quotients
#check RelativeEnd.exists_image_quotient
#check RelativeEnd.exists_extension

example (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] [F.Full]
    (X V : D) [Projective X] :
    Function.Surjective (fun b : tensorLeft X ⟶ tensorRight V => Functor.whiskerLeft F b) :=
  fun a => RelativeEnd.exists_extension k F X V a

#print axioms SimpleProjectiveCovers.exists_extension_of_quotients
#print axioms RelativeEnd.exists_image_quotient
#print axioms RelativeEnd.exists_extension
