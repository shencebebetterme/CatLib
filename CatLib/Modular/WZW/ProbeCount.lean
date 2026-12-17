/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:17:15 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeMultiplicity
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Dimension-weighted counts on the closed alcove

The number of copies of a simple is bounded by its Hom dimension.
An upper bound on the Hom space therefore fixes the sign of the
difference on edges where both dimensions are known.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (a b : Weight t k)
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
local notation "W" => Weight t (k+1)
local notation "D" => probeDifference hk a b f

def countLabel (x : W) := (univ.filter (fun i => f i = x)).card

theorem countLabel_pos (x : W) (h : ∃ i, f i = x) : 0 < countLabel f x := by
  obtain ⟨i,hi⟩ := h
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

include e in
theorem countLabel_le (x : W) :
    countLabel f x ≤
      Module.finrank ℂ (x.closedModule hk ⟶ a.integrableModule ⊗ b.integrableModule) := by
  let V := fun i => (f i).closedModule hk
  have d := ((Linear.homCongr ℂ (Iso.refl (x.closedModule hk)) e).trans
    (homBiproductLinearEquiv ℂ (x.closedModule hk) V)).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)
  rw [d, countLabel]
  refine le_trans (b := ∑ i, if f i = x then 1 else 0) ?_ ?_
  · simp
  apply sum_le_sum
  intro i _
  split
  · rename_i hi
    have eq : V i = x.closedModule hk := congrArg (fun y : W => y.closedModule hk) hi
    rw [eq]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,id_nonzero _⟩
  exact Nat.zero_le _

theorem probeDifference_count (c : Weight t k) :
    (D) (closedLabel c) =
      (a.qdim : ℂ) * ((countLabel f (closedLabel c) : ℂ) *
        t.probeValue k c.integrableModule 0) -
      t.probeValue k a.integrableModule 0 * (t.verlinde k b a c * (c.qdim : ℂ)) := by
  rw [probeDifference_interior, ← sum_filter]
  congr 2
  rw [sum_congr (g := fun _ => t.probeValue k c.integrableModule 0) rfl
    (fun i hi => by rw [(mem_filter.mp hi).2]; rfl), sum_const,nsmul_eq_mul]
  rfl

include e in
theorem probeDifference_nonpos (c : Weight t k) (n : ℕ)
    (ha : t.probeValue k a.integrableModule 0 = (a.qdim : ℂ))
    (hc : t.probeValue k c.integrableModule 0 = (c.qdim : ℂ))
    (hv : t.verlinde k b a c = n)
    (hm : Module.finrank ℂ (c.integrableModule ⟶ a.integrableModule ⊗ b.integrableModule) ≤ n) :
    ∃ z : ℝ, z ≤ 0 ∧ (D) (closedLabel c) = (z : ℂ) := by
  have le : countLabel f (closedLabel c) ≤ n := (countLabel_le hk a b f e _).trans hm
  refine ⟨a.qdim * ((countLabel f (closedLabel c) : ℝ) - n) * c.qdim, ?_, ?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos a.qdim_pos.le (sub_nonpos.mpr (by exact_mod_cast le)))
      c.qdim_pos.le
  rw [probeDifference_count,ha,hc,hv]
  push_cast
  ring

include e in
theorem dimension_of_edge (c : Weight t k)
    (ha : t.probeValue k a.integrableModule 0 = (a.qdim : ℂ))
    (hv : t.verlinde k b a c = 1)
    (hm : Module.finrank ℂ (c.integrableModule ⟶ a.integrableModule ⊗ b.integrableModule) ≤ 1)
    (hz : (D) (closedLabel c) = 0) :
    t.probeValue k c.integrableModule 0 = (c.qdim : ℂ) := by
  have hc := countLabel_pos f (closedLabel c)
    (occurs_of_probeDifference hk a b f c (hv ▸ one_ne_zero) hz)
  have le : countLabel f (closedLabel c) ≤ 1 := (countLabel_le hk a b f e _).trans hm
  rw [probeDifference_count, ha,hv,show countLabel f (closedLabel c) = 1 by omega,
    Nat.cast_one,one_mul,one_mul,sub_eq_zero] at hz
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne') hz

include e in
theorem probeDifference_of_edge (c : Weight t k)
    (ha : t.probeValue k a.integrableModule 0 = (a.qdim : ℂ))
    (hc : t.probeValue k c.integrableModule 0 = (c.qdim : ℂ))
    (hv : t.verlinde k b a c = 1)
    (hm : Module.finrank ℂ (c.integrableModule ⟶ a.integrableModule ⊗ b.integrableModule) ≤ 1)
    (ho : ∃ i, f i = closedLabel c) : (D) (closedLabel c) = 0 := by
  have hp := countLabel_pos f (closedLabel c) ho
  have le : countLabel f (closedLabel c) ≤ 1 := (countLabel_le hk a b f e _).trans hm
  rw [probeDifference_count, ha,hc,hv,show countLabel f (closedLabel c) = 1 by omega,
    Nat.cast_one,one_mul,sub_self]

end CatLib.WZW.DynkinType
