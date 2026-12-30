/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:19:24 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.WeylDecomposition
public import CatLib.FusionCategory.NearGroup.BasisChange

/-! # A simultaneous character and translation basis -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix Module
local notation "L" => S.left R
local notation "T" => S.middle R
local notation "β" => S.gXg R

variable {D : Type} (coord : G × D ≃ M)

/-- Translation on the first coordinate, preserving each copy. -/
def shift (i : M) (a : G) := coord ((coord.symm i).1 - a,(coord.symm i).2)

omit [Fintype M] [DecidableEq M] in
theorem shift_apply (b : G) (d : D) (a : G) : shift coord (coord (b,d)) a = coord (b - a,d) := by
  simp [shift]

/-- The left and middle actions in the character basis. -/
structure WeylForm : Prop extends S.Normal R where
  separates (a : G) (ha : ∀ b, β a b = 1) : a = 0
  left (a : G) : L a = Matrix.diagonal (fun i => β a (-(coord.symm i).1))
  middle (a : G) : T a = Matrix.of fun i j => if shift coord i a = j then 1 else 0

variable [Fintype G] [Fintype D] {S R} (h : S.Normal R)
  (sep : ∀ a, (∀ b, S.gXg R a b = 1) → a = 0)
include h sep

include coord in
private theorem Normal.invariant_basis :
    Nonempty (Basis D ℂ (S.invariants R)) := by
  have q := (h.decomposition sep).finrank_eq
  rw [Module.finrank_pi_fintype,Module.finrank_pi,← Fintype.card_congr coord,
    Fintype.card_prod,Finset.sum_const,Finset.card_univ,smul_eq_mul] at q
  have e := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := G)) q
  exact ⟨(Module.finBasisOfFinrankEq ℂ _ e).reindex (Fintype.equivFin D).symm⟩

private theorem Normal.exists_translate_matrix :
    ∃ (A : (Matrix M M ℂ)ˣ) (v : D → S.invariants R),
      ∀ i, A.val i = (v (coord.symm i).2).val ᵥ* T (-(coord.symm i).1) := by
  obtain ⟨b⟩ := h.invariant_basis coord sep
  let p : Basis (Σ _ : G, D) ℂ (G → S.invariants R) :=
    Pi.basis (ιs := fun _ : G => D) (Ms := fun _ => S.invariants R) (fun _ => b)
  let B := (p.map (h.decomposition sep)).reindex ((Equiv.sigmaEquivProd G D).trans coord)
  let Y := Pi.basisFun ℂ M
  have good : IsUnit (Y.toMatrix B)ᵀ := by
    rw [Matrix.isUnit_transpose]
    exact IsUnit.of_mul_eq_one (B.toMatrix Y) (by rw [Basis.toMatrix_mul_toMatrix,
      Basis.toMatrix_self])
  refine ⟨good.unit,b,?_⟩
  intro i
  have eq : good.unit.val i = B i := by
    funext j
    change Y.toMatrix B j i = _
    rw [Basis.toMatrix_apply]
    exact Pi.basisFun_repr ℂ M _ _
  rw [eq,Basis.reindex_apply,Basis.map_apply,Pi.basis_apply]
  change h.decomposition sep (Pi.single (coord.symm i).1 (b (coord.symm i).2)) = _
  generalize coord.symm i = t
  change (∑ a, ((Pi.single t.1 (b t.2) : G → S.invariants R) a).val ᵥ* T (-a)) = _
  rw [Finset.sum_eq_single t.1]
  · rw [Pi.single_eq_same]
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha,Submodule.coe_zero,zero_vecMul]
  · simp

/-- Put both generators in a prescribed simultaneous character basis. -/
theorem Normal.exists_weyl :
    ∃ A : (Matrix M M ℂ)ˣ, S.WeylForm (S.basisChange A • R) coord := by
  obtain ⟨A,v,q⟩ := h.exists_translate_matrix coord sep
  refine ⟨A,S.basis_normal R A h,?_,?_,?_⟩
  · intro a ha
    apply sep a
    intro b
    rw [← S.basis_gXg R A,ha]
  · intro a
    apply A.isUnit.mul_left_inj.mp
    rw [S.basis_left]
    ext i j
    rw [diagonal_mul,S.basis_gXg]
    change (A.val i ᵥ* L a) j = β a (-(coord.symm i).1) * A.val i j
    rw [q,eigen_shift]
    rfl
  · intro a
    apply A.isUnit.mul_left_inj.mp
    rw [S.basis_middle]
    ext i j
    have w : A.val i ᵥ* T a = A.val (shift coord i a) := by
      rw [q,q,vecMul_vecMul,h.middle_plus]
      simp [shift,sub_eq_neg_add]
    change (A.val i ᵥ* T a) j = _
    rw [w,Matrix.mul_apply]
    simp

end CatLib.FusionMultiplicity.NearGroup
