/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:17:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaRestrictAlong
public import CatLib.TensorCategory.Module.MoritaLinearEquivalence
public import CatLib.TensorCategory.Module.MoritaTransport

/-! # Transport of a Morita witness across an equivalence of endomorphism categories -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C B L M N : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* B] [Abelian B] [Linear k B] [MonoidalCategory B]
    [Category* L] [Abelian L] [Linear k L] [MonoidalCategory L]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction B N] [LinearModuleCategory B N k]

/-- Forget the two tensor reversals in the functor out of L. -/
def endEquivalence (t : MoritaDualEquivalence (C := B) (D := L) k N) :
    L ≌ RightExactModuleFunctor B N N k :=
  t.reverseEquivalence.trans (mopMopEquivalence _)

instance endEquivalence_monoidal (t : MoritaDualEquivalence (C := B) (D := L) k N) :
    t.endEquivalence.functor.Monoidal :=
  inferInstanceAs (t.reverseEquivalence.functor ⋙ (mopMopEquivalence _).functor).Monoidal

instance endEquivalence_linear (t : MoritaDualEquivalence (C := B) (D := L) k N) :
    t.endEquivalence.functor.Linear k where
  map_smul f r := congrArg Quiver.Hom.unmop (t.equiv.functor.map_smul r f.mop)

/-- A tensor equivalence of the two categories of module endofunctors
transports a Morita comparison, even with different acting categories. -/
def ofEndComparison
    (e : RightExactModuleFunctor C M M k ≌ RightExactModuleFunctor B N N k)
    [e.functor.Monoidal] [e.functor.Linear k]
    (t : MoritaDualEquivalence (C := B) (D := L) k N) :
    MoritaDualEquivalence (C := C) (D := L) k M := by
  letI := e.inverseMonoidal
  let g := t.endEquivalence.trans e.symm
  letI : g.functor.Monoidal := inferInstanceAs (t.endEquivalence.functor ⋙ e.inverse).Monoidal
  letI : g.functor.Linear k := inferInstanceAs ((t.endEquivalence.functor ⋙ e.inverse).Linear k)
  exact ofEndEquivalence k g

end CatLib.MoritaDualEquivalence
