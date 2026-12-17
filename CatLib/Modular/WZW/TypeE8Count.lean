/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:11:25 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Difference
public import CatLib.Modular.WZW.TypeE8Balancing
public import CatLib.Modular.WZW.ProbeCount
public import CatLib.Modular.WZW.TypeE8Occurrence
public import CatLib.Modular.WZW.SimpleWeightMultiplicity
public import CatLib.Modular.WZW.TypeE8Diagonal

/-! # Counting the ordinary summands in an adjoint product -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

open Finset

def Accurate (a : L) : Prop := E₈.probeValue k a.integrableModule 0 = (a.qdim : ℂ)

def Solved (a : L) : Prop := ∀ (r : Row hk a) x, r.diff x = 0

def Known (x : W) : Prop :=
  (∀ c : L, x = closedLabel c → Accurate c) ∧
    (E₈.level x.val = k+1 → E₈.probeValue k (x.closedModule (K)) 0 = 0)

theorem known_interior (c : L) (hc : Accurate c) : Known hk (closedLabel c) := by
  refine ⟨fun b e => closedLabel_injective e ▸ hc,fun e => ?_⟩
  exact ((Nat.ne_of_lt (Nat.lt_succ_of_le c.property)) e).elim

theorem ne_of_step (a : L) (x : W) (j : Bool × Fin 120)
    (hj : x.degree = a.degree + step j) : x ≠ closedLabel a := by
  rintro rfl
  exact step_ne_zero j (left_eq_add.mp hj)

theorem adjoint_edge (a c : L) (j : Bool × Fin 120) (hj : c.degree = a.degree + step j) :
    E₈.verlinde k (V) a c = 1 :=
  (adjoint_verlinde hk a c (fun e =>
    ne_of_step a (closedLabel c) j hj (congrArg closedLabel e))).trans (ite_eq_left ⟨j,hj⟩)

theorem edge_bound (a : L) (x : W) (j : Bool × Fin 120)
    (hj : x.degree = a.degree + step j) :
    Module.finrank ℂ (x.closedModule (K) ⟶ a.integrableModule ⊗ (V).integrableModule) ≤ 1 := by
  apply Weight.multiplicity_of_unique_degree (K) a (V) x
  intro u w hu hw
  exact (adjoint_step_index hk j).unique (add_left_cancel (hu.symm.trans hj))
    (add_left_cancel (hw.symm.trans hj))

namespace Row
variable {hk} {a : Weight E₈ k} (r : Row hk a)

def Matches (x : W) : Prop := ∀ i, r.label i = x → Nonempty (r.obj i ≅ x.closedModule (K))

theorem off (x : W) (h : x ≠ closedLabel a) : r.Matches x := by
  rintro i rfl
  exact r.off_diagonal i h

theorem inside (ha : E₈.level a.val < k) (x : W) : r.Matches x := by
  rintro i rfl
  exact r.ordinary i (fun h => ha.ne h.1)

theorem diff_eq (x : W) (h : r.Matches x) :
    r.diff x = probeDifference (K) a (V) r.label x := by
  unfold diff probeDifference
  refine congrArg (· - _) (congrArg (_ * ·) (sum_congr rfl fun i _ => ?_))
  split
  · rename_i hi
    subst x
    exact dim_iso (h _ rfl).some
  rfl

theorem count_le (x : W) (h : r.Matches x) :
    countLabel r.label x ≤
      Module.finrank ℂ (x.closedModule (K) ⟶ a.integrableModule ⊗ (V).integrableModule) := by
  have d := ((Linear.homCongr ℂ (Iso.refl (x.closedModule (K))) r.iso).trans
    (homBiproductLinearEquiv ℂ (x.closedModule (K)) r.obj)).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)
  rw [d,countLabel]
  refine le_trans (b := ∑ i, if r.label i = x then 1 else 0) (by simp) ?_
  apply sum_le_sum
  intro i _
  split
  · rename_i hi
    let e := (h i hi).some
    have : Simple (x.closedModule (K)) := x.simple_closed (K)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨e.inv,fun hz => id_nonzero _ (by rw [← e.inv_hom_id,hz,Limits.zero_comp])⟩
  exact Nat.zero_le _

theorem count_eq (ha : E₈.level a.val < k) (x : W) :
    countLabel r.label x =
      Module.finrank ℂ (x.closedModule (K) ⟶ a.integrableModule ⊗ (V).integrableModule) := by
  have d := ((Linear.homCongr ℂ (Iso.refl (x.closedModule (K))) r.iso).trans
    (homBiproductLinearEquiv ℂ (x.closedModule (K)) r.obj)).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)
  rw [d,countLabel]
  refine Eq.trans (b := ∑ i, if r.label i = x then 1 else 0) (by simp) ?_
  refine sum_congr rfl fun i _ => ?_
  let e := (r.inside ha _ i rfl).some
  have : Simple (x.closedModule (K)) := x.simple_closed (K)
  have : Simple ((r.label i).closedModule (K)) := (r.label i).simple_closed (K)
  rw [(Linear.homCongr ℂ (Iso.refl (x.closedModule (K))) e).finrank_eq,finrank_hom_simple_simple ℂ]
  congr 1
  apply propext
  constructor
  · rintro eq
    rw [eq]
    exact ⟨Iso.refl _⟩
  rintro ⟨f⟩
  exact (closed_label_eq (K) _ _ f.hom (fun hz =>
    id_nonzero _ (by rw [← f.hom_inv_id,hz,Limits.zero_comp]))).symm

theorem hit_retract (x : L) (i : Fin r.n) (h : r.label i = closedLabel x)
    (ho : ¬ r.Outer i) :
    Nonempty (Retract x.integrableModule (a.integrableModule ⊗ (V).integrableModule)) := by
  have hi := r.ordinary i ho
  rw [h] at hi
  exact ⟨(Retract.ofIso hi.some.symm).trans (r.retract i)⟩

end Row

end CatLib.WZW.TypeE8
