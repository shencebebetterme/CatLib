/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:08:29 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Cyclotomic
public import CatLib.Modular.WZW.TypeCExterior

/-! # The weight coordinates and opposition involution in type C -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "V" => exterior hn hk 1
local notation "L" => Fin n → ℤ

theorem eps_induction (P : (L) → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (neg : ∀ x, P x → P (-x))
    (gen : ∀ i : Fin n, P (eps i)) (x : L) : P x := by
  let S : AddSubgroup (L) := {
    carrier := {x | P x}
    zero_mem' := zero
    add_mem' := @add
    neg_mem' := @neg }
  have one (i : Fin n) : P (Pi.single i 1) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases e : i.val = 0
      · convert gen i using 1
        ext j
        simp [eps,Pi.single_apply,e,Fin.ext_iff,eq_comm]
      let j : Fin n := ⟨i.val-1,by omega⟩
      convert add _ _ (gen i) (ih j (by change i.val-1 < i.val; omega)) using 1
      ext l
      simp only [Pi.single_apply,Pi.add_apply,eps,Fin.ext_iff,j]
      split_ifs <;> omega
  have e : ∑ i, (x i) • (Pi.single i 1 : Fin n → ℤ) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e]
  exact S.sum_mem fun i _ => S.zsmul_mem (one i) _

theorem root_neg (t : DynkinType) (x : Fin t.rank → ℤ) :
    t.dynkinCoordinates.symm (-x) = -t.dynkinCoordinates.symm x := by
  have e := t.lattice_add 0 0
  rw [add_zero,left_eq_add] at e
  exact neg_eq_of_add_eq_zero_left (by rw [← t.lattice_add,neg_add_cancel,e]) |>.symm

theorem phase_neg (t : DynkinType) (k : ℕ) (a : Fin t.rank → ℕ) (x : t.levelForm.lattice) :
    t.probePhase k a (-x) = (t.probePhase k a x)⁻¹ :=
  map_inv (weightExponential t.levelForm.form (t.shiftedLevel k)
    (t.shiftWeight a)) (Multiplicative.ofAdd x)

theorem longest_letter (j : Fin n) :
    (T).onLattice (T).longest ((T).dynkinCoordinates.symm (eps j)) =
      -(T).dynkinCoordinates.symm (eps j) := by
  let x := (T).dynkinCoordinates.symm (eps j)
  let a := Weight.vacuum (T) 1
  have e : (T).probePhase 1 a.val ((T).onLattice (T).longest x) =
      (T).probePhase 1 a.val (-x) := by
    have h := (T).levelForm.invariant (T).longest (T).weylVector x
    rw [longest_weylVector,map_neg,LinearMap.neg_apply] at h
    unfold probePhase
    rw [shiftWeight_val]
    rw [show a = Weight.vacuum (T) 1 from rfl,Weight.shifted_vacuum]
    simp only [weightExponential, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, Submodule.coe_neg,map_neg,onLattice]
    rw [← h, neg_neg]
  obtain ⟨⟨b,i⟩,hi⟩ := onLattice_step hn (T).longest (true,j)
  change (T).onLattice (T).longest x = _ at hi
  rw [hi,phase_neg] at e
  cases b
  · change _ = (T).dynkinCoordinates.symm (-eps i) at hi
    change (T).probePhase 1 a.val ((T).dynkinCoordinates.symm (-eps i)) = _ at e
    rw [root_neg (T),phase_neg] at e
    have eq : i = j := letter_injective hn 1 a (inv_injective e)
    subst i
    exact hi.trans (root_neg _ _)
  · exact False.elim (letter_ne_inv hn 1 a i j e)

theorem longest_neg (x : (T).levelForm.lattice) :
    (T).onLattice (T).longest x = -x := by
  obtain ⟨d,rfl⟩ := (T).dynkinCoordinates.symm.surjective x
  refine eps_induction (fun y => (T).onLattice (T).longest ((T).dynkinCoordinates.symm y) =
    -(T).dynkinCoordinates.symm y) ?_ ?_ ?_ (longest_letter hn) d
  · have e := (T).lattice_add 0 0
    rw [add_zero,left_eq_add] at e
    rw [e]
    exact Subtype.ext (by simp [onLattice])
  · intro x y hx hy
    rw [lattice_add,neg_add,← hx,← hy]
    exact Subtype.ext (map_add _ _ _)
  · intro x hx
    rw [root_neg]
    exact (Subtype.ext (map_neg (T).longest.val _) : (T).onLattice (T).longest
      (-((T).dynkinCoordinates.symm x)) = -(T).onLattice (T).longest _).trans
      (congrArg Neg.neg hx)

theorem charge_eq (a : Weight (T) k) : (T).charge k a = a := by
  apply Weight.shifted_injective
  have h := congrArg Subtype.val (longest_neg hn ((T).charge k a).shifted)
  change (T).longest.val _ = -_ at h
  rw [charge_shifted] at h
  exact Subtype.ext (neg_injective h.symm)

end CatLib.WZW.TypeC
