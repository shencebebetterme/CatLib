/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:53:17 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeOrbit
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.Data.Fin.Rev

/-! # A finite minuscule test in all Dynkin types

The highest root of the dual root system tests the pairing with every
coroot. Its marks differ from the WZW comarks in non-simply laced types.
In particular the test selects the spin node in B and the vector node in C.
-/

@[expose] public section
namespace CatLib.WZW
open RootPairing
set_option backward.isDefEq.respectTransparency false

namespace DynkinType

/-- Dynkin type of the dual root system. -/
def langlandsDual : DynkinType → DynkinType
  | .B n h => .C n h
  | .C n h => .B n h
  | t => t

/-- Node correspondence under duality, reversing the numbering in F₄ and G₂. -/
def dualNode : (t : DynkinType) → Fin t.rank ≃ Fin t.langlandsDual.rank
  | .F₄ => Fin.revPerm
  | .G₂ => Fin.revPerm
  | .A .. | .B .. | .C .. | .D .. | .E₆ | .E₇ | .E₈ => _root_.Equiv.refl _

theorem dual_cartan (t : DynkinType) : ∀ i j,
    t.langlandsDual.cartan (t.dualNode i) (t.dualNode j) = t.cartan j i := by
  cases t with
  | A n _ => exact fun i j => (CartanMatrix.A_isSymm n).apply j i
  | B n _ => exact fun i j => congrFun (congrFun (CartanMatrix.B_transpose n).symm i) j
  | C n _ => exact fun i j => congrFun (congrFun (CartanMatrix.C_transpose n).symm i) j
  | D n _ => exact fun i j => (CartanMatrix.D_isSymm n).apply j i
  | _ => decide

/-- Coefficients of the highest root of the dual system, in the original node order. -/
def dualMark (t : DynkinType) (i : Fin t.rank) : ℕ :=
  t.langlandsDual.mark (t.dualNode i)

noncomputable section
variable (t : DynkinType)

/-- Match the simple coroots of `t` to the simple roots of its dual type. -/
def dualSimple : (t.base ℝ).flip.support ≃ (t.langlandsDual.base ℝ).support :=
  (t.simpleIndex ℝ).symm.trans (t.dualNode.trans (t.langlandsDual.simpleIndex ℝ))

theorem dualSimple_cartan (i j : (t.base ℝ).flip.support) :
    (t.langlandsDual.base ℝ).cartanMatrix (t.dualSimple i) (t.dualSimple j) =
      (t.base ℝ).flip.cartanMatrix i j := by
  obtain ⟨i,rfl⟩ := (t.simpleIndex ℝ).surjective i
  obtain ⟨j,rfl⟩ := (t.simpleIndex ℝ).surjective j
  apply FaithfulSMul.algebraMap_injective ℤ ℝ
  simp only [Base.cartanMatrix, Base.algebraMap_cartanMatrixIn_apply, pairing_flip,
    dualSimple, _root_.Equiv.trans_apply, simple_pairing_real, dual_cartan]
  exact congrArg₂ (fun i j => (t.cartan i j : ℝ))
    ((t.simpleIndex ℝ).symm_apply_apply j) ((t.simpleIndex ℝ).symm_apply_apply i)

/-- Root-system identification induced by transposition of the Cartan matrix. -/
def dualRootEquiv : (t.rootPairing ℝ).flip.Equiv (t.langlandsDual.rootPairing ℝ) :=
  (t.base ℝ).flip.equivOfCartanMatrixEq (t.langlandsDual.base ℝ)
    t.dualSimple t.dualSimple_cartan

theorem dualRootEquiv_simple (i : Fin t.rank) :
    t.dualRootEquiv.indexEquiv (t.simpleIndex ℝ i) =
      t.langlandsDual.simpleIndex ℝ (t.dualNode i) := by
  apply (t.langlandsDual.rootPairing ℝ).root.injective
  rw [← RootPairing.Hom.root_weightMap_apply _ _ _ t.dualRootEquiv.toHom]
  let b := (t.base ℝ).flip
  let c := t.langlandsDual.base ℝ
  change b.toWeightBasis.equiv c.toWeightBasis t.dualSimple
    ((t.rootPairing ℝ).flip.root (t.simpleIndex ℝ i)) = _
  rw [← b.toWeightBasis_apply (t.simpleIndex ℝ i)]
  rw [Module.Basis.equiv_apply, c.toWeightBasis_apply]
  congr 2
  exact congrArg (fun j => t.langlandsDual.simpleIndex ℝ (t.dualNode j))
    ((t.simpleIndex ℝ).symm_apply_apply i)

end
end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

/-- Integer test against the highest root of the dual system. -/
def dualLevel : ℕ := ∑ i, t.dualMark i * a.val i

/-- The root-theoretic condition is decidable by a sum of natural numbers. -/
theorem minuscule_iff : a.IsMinuscule ↔ a.dualLevel ≤ 1 := by
  let P := t.rootPairing ℝ
  let Q := t.langlandsDual.rootPairing ℝ
  let E := t.dualRootEquiv
  let x := P.toLinearMap.toPerfPair.symm (t.levelForm.form a.vector)
  let y := E.coweightEquiv.symm x
  have eval (i) : Q.root' (E.indexEquiv i) y = t.levelForm.form a.vector (P.coroot i) := by
    rw [show y = E.coweightEquiv.symm x from rfl, E.root'_coweightEquiv]
    exact congrArg (fun l => l (P.coroot i))
      (P.toLinearMap.toPerfPair.apply_symm_apply (t.levelForm.form a.vector))
  have simple (i : Fin t.rank) :
      Q.root' (t.langlandsDual.simpleIndex ℝ (t.dualNode i)) y = a.val i := by
    rw [← t.dualRootEquiv_simple, eval, t.simple_coroot, a.vector_pairing]
  have dom : ∀ i ∈ (t.langlandsDual.base ℝ).support, 0 ≤ Q.root' i y := by
    intro j hj
    obtain ⟨i,h⟩ := (t.langlandsDual.simpleIndex ℝ).surjective ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := t.dualNode.surjective i
    rw [← show (t.langlandsDual.simpleIndex ℝ (t.dualNode i)).val = j from
      congrArg Subtype.val h, simple]
    positivity
  have top : Q.root' (t.langlandsDual.base ℝ).highestRoot y = (a.dualLevel : ℝ) := by
    change Q.toLinearMap (Q.root _) y = _
    rw [t.langlandsDual.root_highestRoot, pi_eq_sum_univ' (fun i => (t.langlandsDual.mark i : ℝ)),
      map_sum, LinearMap.sum_apply, ← _root_.Equiv.sum_comp t.dualNode]
    simp only [dualLevel, Nat.cast_sum, Nat.cast_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.map_smul₂, smul_eq_mul, ← t.langlandsDual.simple_root ℝ (t.dualNode i)]
    exact congrArg ((t.dualMark i : ℝ) * ·) (simple i)
  constructor
  · intro h
    obtain ⟨i,hi⟩ := E.indexEquiv.surjective (t.langlandsDual.base ℝ).highestRoot
    have e := (abs_le.mp (h i)).2
    rw [← eval, hi, top] at e
    exact_mod_cast e
  intro h i
  have bound (j) : Q.root' j y ≤ 1 := by
    refine (root'_le_root'_highestRoot dom j).trans ?_
    rw [top]
    exact_mod_cast h
  let := Q.indexNeg
  have e := bound (-(E.indexEquiv i))
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at e
  rw [← eval]
  exact abs_le.mpr ⟨neg_le.mp e, bound _⟩

instance minusculeDecidable : Decidable a.IsMinuscule :=
  decidable_of_iff _ a.minuscule_iff.symm

end Weight
end CatLib.WZW
