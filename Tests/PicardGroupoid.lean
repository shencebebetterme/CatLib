/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:27:46 +08:00
-/
import CatLib.TensorCategory.Center.PicardAutomorphisms

noncomputable section
open CatLib CategoryTheory
universe u v w
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [FiniteTensorCategory k C] [BraidedCategory C]

example : Groupoid.{max u v} (PicardModule k C) := inferInstance

example (M N : PicardModule k C) : Nonempty (M ⟶ N) ↔
    Quotient.mk (PicardModule.equivalence k C) M = Quotient.mk _ N :=
  M.nonempty_hom_iff N

example (M N : PicardModule k C) (S T : ModuleEquivalence C M.carrier N.carrier) :
    PicardModule.ofEquivalence S = PicardModule.ofEquivalence T ↔
      Nonempty (S.toModuleFunctor ≅ T.toModuleFunctor) :=
  PicardModule.ofEquivalence_eq_iff S T

example (M : PicardModule k C) : Aut M ≃* (Skeleton C)ˣ := M.autEquiv

#print axioms PicardModule.groupoid
#print axioms PicardModule.nonempty_hom_iff
#print axioms PicardModule.autEquiv

example (M N : PicardModule k C) (e : M ≅ N) (f : Aut M) :
    N.autEquiv (Aut.autMulEquivOfIso e f) = M.autEquiv f :=
  PicardModule.autEquiv_conj e f

#print axioms PicardModule.negative_aut
#print axioms PicardModule.autEquiv_conj
