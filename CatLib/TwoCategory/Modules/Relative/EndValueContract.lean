/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:31:32 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndContract
public import CatLib.TwoCategory.Modules.Relative.FreeInternal
public import CatLib.TensorCategory.Module.RelativeMiddleHom

/-! # Computing contractions of free bimodule endofunctors

For a pair of free endofunctors, the canonical contraction is identified
with the central Hom formula on the corresponding middle insertions.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction endLeftAction endRightAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{max v u,v} k C D} {N : FiniteBimoduleCategory.{max v u,v} k D E}
    {P : FiniteBimoduleCategory.{max v u,v} k C E}
    (T : BimoduleTensorProduct.{v,max v u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "W" => T.tensor.obj

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
variable {F F' : M.endCat} {G G' : N.endCat} {Z : Center D} (m : M.carrier) (n : N.carrier)
    (r : F ⟶ F' ⊙ᵣ Z) (s : Z ⊙ₗ G ⟶ G')

variable (f : m ⟶ (M.eval m).obj F) (g : n ⟶ (N.eval n).obj G)
local notation "y" => (M.eval m).obj F'
local notation "z" => (N.eval n).obj G'
local notation "L" => (M.endEmbedding.obj F').unmop.toFunctor

theorem endValue_contract (d : D) :
    (endValue T f g ((endBalanced T).contract Z r s)).app d ≫
      (middleEndIso T m n F' G').hom.app d =
    (W).contract Z.1
      ((freeRightValue m r f) ⊵ᵣ d ≫ (αᵣ y Z.1 d).inv ≫
        y ⊴ᵣ (Z.2.β d).hom ≫ (αᵣ y d Z.1).hom)
      (Z.1 ⊴ₗ g ≫ (N.eval n).map s) := by
  let x := m ⊙ᵣ d
  let H := (endBalanced T).contract Z r s
  let i := f ⊵ᵣ d ≫ μₗ (M.endEmbedding.obj F).unmop.toFunctor (mop d) m
  change (((W).first n).map i ≫ ((W).second ((M.eval x).obj F)).map g ≫
      (endTensorApp T F G x n).inv ≫ (P.eval ((B).obj (x,n))).map H) ≫
    (endTensorApp T F' G' x n).hom ≫ ((W).first z).map (δₗ (L) (mop d) m) = _
  rw [assoc, assoc, assoc, ← assoc _ (endTensorApp T F' G' x n).hom, endContract_app,
    assoc, Iso.inv_hom_id_assoc]
  erw [contractSandwich T Z.1 i g (_ ≫ (M.endRightIso x F' Z).hom) ((N.eval n).map s)
    (δₗ (L) (mop d) m)]
  simp only [i, assoc]
  rw [freeRightValue_translate]

variable {f g m n}
open CentralEnd

theorem IsFreeEnd.contract_bijective (h : IsFreeEnd F f) (j : IsFreeEnd G g)
    (F' : M.endCat) (G' : N.endCat)
    {Y : D} (u : ModuleInternalHom D n ((N.eval n).obj G') Y) (A : Presentation D) :
    Function.Bijective (fun r : F ⟶ F' ⊙ᵣ centralInductionObj A Y =>
      (endBalanced T).contract _ r (j.internalHom u A).eval) := by
  let X := centralInductionObj A Y
  let I := middleEndIso T m n F' G'
  let e := (Equiv.ofBijective _ (h.endValue_bijective T j ((J).obj (F',G')))).trans
    ((Iso.refl _).homCongr I)
  let l := (Equiv.ofBijective _ (freeRightValue_bijective h F' X)).trans
    ((S).middleHom m ((M.eval m).obj F') u A)
  let c := fun r : F ⟶ F' ⊙ᵣ X => (endBalanced T).contract _ r (j.internalHom u A).eval
  have w (r : F ⟶ F' ⊙ᵣ X) : e (c r) = l r := by
    change 𝟙 _ ≫ endValue T f g ((endBalanced T).contract X r (j.internalHom u A).eval) ≫ I.hom =
      (S).middleHom m ((M.eval m).obj F') u A (freeRightValue m r f)
    rw [id_comp]
    ext d
    rw [NatTrans.comp_app, endValue_contract, RelativeDeligneTensorProduct.middleHom_app,
      j.internalHom_eval]
    rfl
  change Function.Bijective c
  rw [show c = l.trans e.symm from funext fun r => (e.symm_apply_eq.mpr (w r).symm).symm]
  exact (l.trans e.symm).bijective

end CatLib.FiniteBimoduleCategory
