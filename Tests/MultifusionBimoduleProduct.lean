/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:42:30 +08:00
-/
import CatLib.FusionCategory.Morita.RelativeProductNonzero

open CatLib CategoryTheory Limits
open CatLib.FiniteSemisimpleBimoduleCategory

universe u
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (M : FiniteSemisimpleBimoduleCategory.{u,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{u,u} k D E)

noncomputable example :
    BimoduleTensorProduct.{u,u} k C D E M.carrier N.carrier (M.relativeProduct N).carrier :=
  M.relativeTensor N

example (hd : IsIndecomposableMultitensorCategory D)
    (m : M.carrier) (hm : ¬ IsZero m) (n : N.carrier) (hn : ¬ IsZero n) :
    ∃ p : (M.relativeProduct N).carrier, ¬ IsZero p :=
  M.relativeProduct_nonzero N hd m hm n hn

#print axioms CatLib.FiniteSemisimpleBimoduleCategory.relativeTensor
#print axioms CatLib.FiniteSemisimpleBimoduleCategory.relativeProduct_nonzero

-- Forgetting semisimplicity preserves the model and exterior pairing definitionally.
example : (M.relativeProduct N).toFinite = M.toFinite.relativeProduct N.toFinite := rfl

example : (M.relativeTensor N).toRelativeDeligneTensorProduct =
    (M.toFinite.relativeTensor N.toFinite).toRelativeDeligneTensorProduct := rfl

section
variable {K : Type*} [Field K] {A B F : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} F]
    [FiniteMultitensorCategory K A] [FiniteMultitensorCategory K B] [FiniteMultitensorCategory K F]
    (L : FiniteBimoduleCategory.{u,u} K A B) (R : FiniteBimoduleCategory.{u,u} K B F)

example : ∃ P : FiniteBimoduleCategory.{u,u} K A F,
    Nonempty (BimoduleTensorProduct.{u,u} K A B F L.carrier R.carrier P.carrier) :=
  ⟨L.relativeProduct R, ⟨L.relativeTensor R⟩⟩

example (hd : IsIndecomposableMultitensorCategory B)
    (m : L.carrier) (hm : ¬ IsZero m) (n : R.carrier) (hn : ¬ IsZero n) :
    ∃ p : (L.relativeProduct R).carrier, ¬ IsZero p :=
  L.relativeProduct_nonzero R hd m hm n hn

#print axioms CatLib.FiniteBimoduleCategory.relativeTensor
#print axioms CatLib.FiniteBimoduleCategory.relativeProduct_nonzero
#print axioms CatLib.RelativeDeligneTensorProduct.exactAt_of_pure
end
