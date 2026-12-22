/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:09:08 +08:00
-/
module

public import CatLib.Models.WZW.Fields.ScaledForm
public import CatLib.Modular.WZW.CharacterWeights

/-! # Computing cyclotomic automorphisms on the columns of the character table -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k

namespace ScaledForm
variable (A : ScaledForm t d)
open QuantumGroup.Lusztig WeightModule

def column (a : Weight t k) : L := A.position (fun j => (a.val j : ℤ)+1)

def evaluate (m : ℕ) (a : Weight t k) (p : L) : ℂ :=
  let := a.alcoveFintype
  ∑ j, zeta m ^ (∑ i, p i * a.alcoveModule.p.degree j i)

theorem eval_column (a b : Weight t k) :
    evaluate (d*κ) a (A.column b) = t.character k a.val b := by
  let := a.alcoveFintype
  rw [← a.actualCharacter_eq b (t.characters a),Weight.actualCharacter]
  exact sum_congr rfl fun i _ => (A.phase _ _).symm

theorem eval_mod {m : ℕ} (hm : 0 < m) (a : Weight t k) {p q : L}
    (e : ∀ i, p i ≡ q i [ZMOD (m : ℤ)]) :
    evaluate m a p = evaluate m a q := by
  let := a.alcoveFintype
  refine sum_congr rfl fun j _ => ?_
  have h : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  apply eq_of_inv_mul_eq_one
  rw [← zpow_neg,← zpow_add₀ (show zeta m ≠ 0 from Complex.exp_ne_zero _),
    neg_add_eq_sub,← Finset.sum_sub_distrib,h.zpow_eq_one_iff_dvd]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp (e i)) _

def reflect (t : DynkinType) (p : Fin t.rank → ℤ) (i : Fin t.rank) : Fin t.rank → ℤ :=
  fun j => p j - if j = i then ∑ l, p l * t.cartan i l else 0

theorem eval_reflect (m : ℕ) (a : Weight t k) (p : L) (i : I) :
    evaluate m a (reflect t p i) = evaluate m a p := by
  let := a.alcoveFintype
  let w := t.weylEquiv (t.wordEval [i])
  let f := fun x : t.levelForm.lattice => zeta m ^ (∑ j, p j * t.dynkinCoordinates x j)
  have h := t.sum_onLattice k a.alcoveModule a.integrableModule.property w f
  dsimp only [w,f] at h
  simp only [t.onLattice_word k,Equiv.apply_symm_apply,Weyl.degree_cons,Weyl.degree_nil] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  let x := a.alcoveModule.p.degree j
  change zeta m ^ (∑ l, reflect t p i l * x l) =
    zeta m ^ (∑ l, p l * (x l - x i * t.cartan i l))
  congr 1
  simp only [reflect,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,ite_true,mul_sub,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  ring

theorem eval_word (m : ℕ) (a : Weight t k) (p : L) (w : List (I)) :
    evaluate m a (w.foldl (reflect t) p) = evaluate m a p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => rw [List.foldl_cons,ih,eval_reflect]

theorem action (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ (zeta (d*κ)) = zeta (d*κ) ^ e)
    (b c : Weight t k) (w : List (I))
    (h : ∀ i, e * A.column b i ≡ w.foldl (reflect t) (A.column c) i [ZMOD ((d*κ : ℕ) : ℤ)])
    (a : Weight t k) : σ (t.character k a.val b) = t.character k a.val c := by
  rw [← A.eval_column,← A.eval_column,← eval_word _ _ (A.column c) w]
  have eq : σ (evaluate (d*κ) a (A.column b)) =
      evaluate (d*κ) a (fun i => (e : ℤ) * A.column b i) := by
    let := a.alcoveFintype
    unfold evaluate
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_zpow₀,g,← zpow_natCast,← zpow_mul,Finset.mul_sum]
    simp only [mul_assoc]
  exact eq.trans (eval_mod (Nat.mul_pos A.pos (t.shiftedLevel_pos _)) a h)

end ScaledForm
end CatLib.WZW
