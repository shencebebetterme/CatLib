/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:39:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanObstruction

/-! # Two invariant hyperplanes sharing a codimension two kernel -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
local notation "M" => End ℂ V

theorem sup_preserved {A C P : M} (a : Commute P A) (c : Commute P C)
    {v : V} (h : v ∈ LinearMap.ker A ⊔ LinearMap.ker C) :
    P v ∈ LinearMap.ker A ⊔ LinearMap.ker C := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  apply Submodule.add_mem_sup
  · change A (P u) = 0
    rw [← End.mul_apply,← a.eq,End.mul_apply,show A u = 0 from hu,map_zero]
  change C (P w) = 0
  rw [← End.mul_apply,← c.eq,End.mul_apply,show C w = 0 from hw,map_zero]

variable [FiniteDimensional ℂ V]

theorem ker_range_full {H : M} (sq : ∀ v, H (H v) = 0 → H v = 0) :
    LinearMap.ker H ⊔ LinearMap.range H = ⊤ := by
  have inf : LinearMap.ker H ⊓ LinearMap.range H = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hk,u,rfl⟩
    exact sq u hk
  apply Submodule.eq_top_of_finrank_eq
  have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker H) (LinearMap.range H)
  rw [inf,finrank_bot,add_zero,add_comm,LinearMap.finrank_range_add_finrank_ker] at e
  exact e

theorem hyperplane_pair {W U : Submodule ℂ V} (d : finrank ℂ W + 1 = finrank ℂ V)
    (e : finrank ℂ U + 1 = finrank ℂ V) (ne : W ≠ U) : W ⊔ U = ⊤ := by
  have lt : W < W ⊔ U := lt_iff_le_not_ge.mpr ⟨le_sup_left,fun h =>
    ne (Submodule.eq_of_le_of_finrank_le (sup_le_iff.mp h).2 (by omega)).symm⟩
  have := Submodule.finrank_lt_finrank_of_lt lt
  have := Submodule.finrank_le (W ⊔ U)
  exact Submodule.eq_top_of_finrank_eq (by omega)

theorem kernel_choice {A C H : M} (a : Commute H A) (c : Commute H C)
    (sq : ∀ v, H (H v) = 0 → H v = 0)
    {W U : Submodule ℂ V}
    (w : W = LinearMap.ker A ⊔ LinearMap.ker C)
    (u : U = LinearMap.ker H ⊔ LinearMap.ker C)
    (d : finrank ℂ W + 1 = finrank ℂ V) (e : finrank ℂ U + 1 = finrank ℂ V)
    (f : finrank ℂ (LinearMap.ker C) + 1 = finrank ℂ W) :
    W = U ∨ W = LinearMap.range H ⊔ LinearMap.ker C := by
  by_cases ne : W = U
  · exact .inl ne
  right
  have sub : LinearMap.ker C ≤ W := w.symm ▸ le_sup_right
  have t : LinearMap.range H ≤ W := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show v ∈ W ⊔ U by
      rw [hyperplane_pair d e ne]; trivial)
    rw [u] at hy
    obtain ⟨z,hz,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,map_add,show H z = 0 from hz,zero_add]
    rw [w] at hx ⊢
    exact Submodule.add_mem _ (sup_preserved a c hx)
      (sup_preserved a c (Submodule.mem_sup_right hb))
  have lt : LinearMap.ker C < LinearMap.range H ⊔ LinearMap.ker C := by
    refine lt_iff_le_not_ge.mpr ⟨le_sup_right,fun le => ?_⟩
    have full : U = ⊤ := by
      rw [u]
      apply top_unique
      rw [← ker_range_full sq]
      exact sup_le_sup_left (sup_le_iff.mp le).1 _
    rw [full,finrank_top] at e
    omega
  have := Submodule.finrank_lt_finrank_of_lt lt
  exact (Submodule.eq_of_le_of_finrank_le (sup_le t sub) (by omega)).symm

omit [FiniteDimensional ℂ V] in
theorem preserves_plane (ρ : Representation ℂ G V) {g : G} {C H : M}
    (h : Commute (ρ g) H) (c : Commute (ρ g) C) {W : Submodule ℂ V}
    (choice : W = LinearMap.ker H ⊔ LinearMap.ker C ∨
      W = LinearMap.range H ⊔ LinearMap.ker C) :
    g ∈ preservesKernel ρ W.mkQ := by
  have keep (P : M) (a : Commute P H) (b : Commute P C) (v : V) (hv : v ∈ W) : P v ∈ W := by
    rcases choice with eq|eq
    · rw [eq] at hv ⊢
      exact sup_preserved a b hv
    rw [eq] at hv ⊢
    obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,← End.mul_apply,a.eq,End.mul_apply]
    apply Submodule.add_mem_sup (show H (P x) ∈ LinearMap.range H from ⟨_,rfl⟩)
    change C (P y) = 0
    rw [← End.mul_apply,← b.eq,End.mul_apply,show C y = 0 from hy,map_zero]
  have inv (P : M) (t : Commute (ρ g) P) : Commute (ρ g⁻¹) P := by
    show ρ g⁻¹ * P = P * ρ g⁻¹
    calc
      _ = ρ g⁻¹ * P * (ρ g * ρ g⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← mul_assoc,mul_assoc _ P,← t.eq,← mul_assoc,← map_mul,inv_mul_cancel,
        map_one,one_mul]
  intro v
  change Submodule.Quotient.mk (ρ g v) = (0 : V ⧸ W) ↔ Submodule.Quotient.mk v = (0 : V ⧸ W)
  rw [Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
  refine ⟨fun t => ?_,keep _ h c v⟩
  have e := keep _ (inv _ h) (inv _ c) _ t
  rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at e

end CatLib.Frobenius.External.Chord
