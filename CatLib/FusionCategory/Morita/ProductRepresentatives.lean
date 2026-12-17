/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:16:51 +08:00
-/
module

public import CatLib.FusionCategory.Morita.CenterMultiplication
public import CatLib.TensorCategory.Module.BimoduleTensorSource
public import CatLib.TensorCategory.Module.BimoduleTensorTarget

/-! # Relative tensor products on chosen representatives

A relation `[M] ⊠ [N] = [P]` can be tested on *any* representatives.
The equivalences of the two sources transport balancing and the outer
actions. The equivalence of the target transports the universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvertibleBimoduleClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u v

variable {k : Type*} [Field k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : InvertibleBimoduleRepresentative.{u,v} k C D}
    {N : InvertibleBimoduleRepresentative.{u,v} k D E}
    {P : InvertibleBimoduleRepresentative.{u,v} k C E}

/-- The relative product can be realized on the chosen representatives,
including both actions and the two equivariance structures. -/
theorem isProduct_of_iff :
    IsProduct (of M) (of N) (of P) ↔
      Nonempty (BimoduleTensorProduct.{v,u} k C D E M.val.carrier N.val.carrier P.val.carrier) := by
  constructor
  · rintro ⟨M',N',P',a,b,c,⟨T⟩⟩
    obtain ⟨F⟩ := (of_eq_iff M M').mp a.symm
    obtain ⟨G⟩ := (of_eq_iff N N').mp b.symm
    obtain ⟨H⟩ := (of_eq_iff P' P).mp c
    let := M.val.functor_linear M'.val F.functor
    let := N.val.functor_linear N'.val G.functor
    let := P'.val.functor_linear P.val H.functor
    exact ⟨(T.ofSourceEquivalence F G).ofTargetEquivalence H⟩
  · rintro ⟨T⟩
    exact isProduct_of T

/-- Simultaneous products for a family of representatives exist exactly
when their classes are multiplicative. -/
theorem isMultiplicative_of_iff {G : Type*} [Mul G]
    (A : G → InvertibleBimoduleRepresentative.{u,v} k C C) :
    IsMultiplicative (fun g => of (A g)) ↔
      ∀ g h, Nonempty (BimoduleTensorProduct.{v,u} k C C C (A g).val.carrier
        (A h).val.carrier (A (g*h)).val.carrier) :=
  ⟨fun t g h => isProduct_of_iff.mp (t g h), isMultiplicative_of A⟩

end CatLib.InvertibleBimoduleClass
