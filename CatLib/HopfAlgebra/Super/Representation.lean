/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:15:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Affine
public import CatLib.HopfAlgebra.ComoduleTensor.Basic

/-! # Finite representations with prescribed parity

A finite right comodule is a rational left module over the convolution
dual. The action of the distinguished point is the only possible parity.
The adjoint identity implies that the coaction is even, so there is no
extra obstruction and every ordinary comodule morphism is even.
-/

@[expose] public section
noncomputable section
namespace CatLib.AffineSupergroup.ParityPoint
open CategoryTheory Coalgebra WithConv Module TensorProduct finiteRational
open scoped ModuleCat TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {k H : Type u} [Field k] [NeZero (2 : k)] [AddCommGroup H] [Module k H]
    [Coalgebra k H] {G : AffineSupergroup k H} (z : ParityPoint k H G)
local notation "D" => WithConv (Dual k H)
local notation "Z" => toConv z.eval
local notation "E" => WithConv.linearEquiv k (H →ₗ[k] k)

def action (V : FiniteRightComodule k H) : Module.End k V.obj :=
  contract V.obj z.eval ∘ₗ V.coaction.coact

omit [NeZero (2 : k)] in
theorem contract_apply (V : FiniteRightComodule k H) (f : D) (v : V.obj) :
    contract V.obj f.ofConv (V.coaction.coact v) = f • v :=
  contract_coact (E) V f v

omit [NeZero (2 : k)] in
theorem action_apply (V : FiniteRightComodule k H) (v : V.obj) : z.action V v = (Z) • v :=
  contract_apply V (Z) v

omit [NeZero (2 : k)] in
theorem action_square (V : FiniteRightComodule k H) (v : V.obj) :
    z.action V (z.action V v) = v := by
  rw [action_apply,action_apply,← mul_smul,z.square,one_smul]

omit [NeZero (2 : k)] in
theorem action_even (V : FiniteRightComodule k H) (v : V.obj) :
    V.coaction.coact (z.action V v) =
      TensorProduct.map (z.action V) G.parity (V.coaction.coact v) := by
  apply contract_ext
  intro f
  let a := toConv f
  have e (w : V.obj ⊗[k] H) :
      contract V.obj a.ofConv (TensorProduct.map (z.action V) G.parity w) =
        z.action V (contract V.obj ((Z) * a * (Z)).ofConv w) := by
    induction w using TensorProduct.inductionOn with
    | add x y i j => simp only [map_add,i,j]
    | tmul x y => rw [TensorProduct.map_tmul,contract_tmul,z.adjoint,contract_tmul,map_smul]
  change contract V.obj a.ofConv _ = contract V.obj a.ofConv _
  rw [e,contract_apply,contract_apply,action_apply,action_apply,
    ← mul_smul,← mul_smul,← mul_assoc,← mul_assoc,z.square,one_mul]

/-- The parity-compatible part of the category of finite G-supermodules.
The even-coaction equation uses the parity on both tensor factors. -/
structure Representation where
  V : FiniteRightComodule k H
  parity : Module.End k V.obj
  square : ∀ v, parity (parity v) = v
  coaction_even : ∀ v, V.coaction.coact (parity v) =
    TensorProduct.map parity G.parity (V.coaction.coact v)
  prescribed : z.action V = parity

/-- The category Rep(G,z) of EGNO 9.11.9. -/
abbrev Rep := InducedCategory (FiniteRightComodule k H) (Representation.V (z := z))

def forget : z.Rep ⥤ FiniteRightComodule k H := inducedFunctor _

omit [NeZero (2 : k)] in
/-- All colinear maps are even because they commute with the action of z. -/
theorem map_even {X Y : Representation z} (f : X.V ⟶ Y.V) (x : X.V.obj) :
    FiniteRightComodule.linear f (X.parity x) = Y.parity (FiniteRightComodule.linear f x) := by
  rw [← X.prescribed,← Y.prescribed,action_apply,action_apply]
  exact map_smul f.hom.hom _ _

def withParity : FiniteRightComodule k H ⥤ z.Rep where
  obj V := (⟨V,z.action V,z.action_square V,z.action_even V,rfl⟩ : Representation z)
  map f := InducedCategory.homMk f

instance withParity_equivalence : z.withParity.IsEquivalence := by
  let e : FiniteRightComodule k H ≌ z.Rep := {
    functor := z.withParity
    inverse := z.forget
    unitIso := Iso.refl _
    counitIso := NatIso.ofComponents (fun X => InducedCategory.isoMk (Iso.refl _)) (by
      intro X Y f
      apply InducedCategory.hom_ext
      exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
    functor_unitIso_comp := by
      intro X
      apply InducedCategory.hom_ext
      exact Category.id_comp (𝟙 X) }
  exact e.isEquivalence_functor

end CatLib.AffineSupergroup.ParityPoint
