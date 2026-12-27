/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:33:56 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndModules
public import CatLib.TwoCategory.Modules.Relative.EndGenerator
public import CatLib.TwoCategory.Modules.Relative.EndValueContract
public import CatLib.TensorCategory.Module.RelativeGeneratorCriterion
public import CatLib.TensorCategory.Center.EndExistence

/-! # Relative multiplication of bimodule endomorphism categories

For a relative tensor product of finite bimodule categories over an
indecomposable finite multitensor category, the canonical monoidal
bifunctor on right exact endofunctors is itself a relative Deligne
product over the middle Drinfeld center.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd monoidalOppositeLeftAction
  endLeftAction endRightAction endLeftLinear endRightLinear
  FiniteMultitensorCategory.reverseTensor CentralEnd.finiteMultitensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5000
universe v
variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{v,v} k C D} {N : FiniteBimoduleCategory.{v,v} k D E}
    {P : FiniteBimoduleCategory.{v,v} k C E}
    (T : BimoduleTensorProduct.{v,v} k C D E M.carrier N.carrier P.carrier)
    (hd : IsIndecomposableMultitensorCategory D)

include hd in
/-- The tensor of endomorphisms has the balanced universal property over the center. -/
def endTensorProduct :
    RelativeDeligneTensorProduct.{v,v} (C := Center D) (M := M.endCat) (N := N.endCat)
      (P := P.endCat) k where
  tensor := endRexBalanced T
  universal A _ _ _ := by
    obtain ⟨m, F, f, pm, hm, pf, hf, h⟩ := M.exists_free_end_generator
    obtain ⟨n, G, g, pn, hn, pg, hg, j⟩ := N.exists_free_end_generator
    let R := endRexBalanced T
    let : Projective (R.obj.toFunctor.obj (F,G)) := h.endTensor_projective T j
    have gen : IsSeparator (R.obj.toFunctor.obj (F,G)) := h.endTensor_separator T j hm hn hd
    obtain ⟨Y, ⟨t⟩⟩ := ModuleInternalHom.exists_rep (C := D) k n ((N.eval n).obj G)
    choose U e b using fun V : D => CentralEnd.exists_end k V
    let J := CentralEnd.ofBijective U e b
    exact (RelativeDeligneTensorProduct.ofGeneratingPair (k := k) (C := Center D)
      (M := M.endCat) (N := N.endCat) (P := P.endCat) R (m := F) (n := G) hf hg gen
      (Y := CentralEnd.centralInductionObj J Y) (j.internalHom t J)
      (IsFreeEnd.contract_bijective.{v,v} T h j F G t J)).universal A

theorem endTensorProduct_tensor : (endTensorProduct T hd).tensor = endRexBalanced T := rfl

end CatLib.FiniteBimoduleCategory
