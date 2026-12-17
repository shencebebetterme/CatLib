/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:41:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionChain

/-! # Accounting for inverse trace factors during graph elimination

A vertex with r outputs carries δ to the power r minus one, truncated
at zero. Distinct-vertex joins preserve this bound. Closing a loop
uses one factor while the last loop uses the moment estimate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open Function
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {E : Type} [DecidableEq E] {D : E → Type} [∀ e, Fintype (D e)]
    {k : Type} [Field k]

variable {A : Atoms D k} {δ : k} {w : AbsoluteValue k ℝ≥0}
    {O I R S : Finset E} {f g : Table D k} {e : E}

def Scaled (A : Atoms D k) (δ : k) (w : AbsoluteValue k ℝ≥0)
    (O I : Finset E) (f : Table D k) :=
  ∃ u, Diagram A δ w O I u ∧ f = δ ^ (O.card - 1) • u


theorem Scaled.supported (hf : Scaled A δ w O I f) : Supported O I f := by
  obtain ⟨u,h,rfl⟩ := hf
  exact Supported.scale h.supported _

theorem join_scale (e : E) (a b : k) :
    join e (a • f) (b • g) = (a*b) • join e f g := by
  funext x y
  simp only [join,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem loop_scale (e : E) (a : k) : loop e (a • f) = a • loop e f := by
  funext x y
  simp only [loop,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem Scaled.join (hd : w δ ≤ 1) (ho : e ∈ O) (hi : e ∈ S)
    (h₁ : Disjoint (O.erase e) R) (h₂ : Disjoint I (S.erase e))
    (hf : Scaled A δ w O I f) (hg : Scaled A δ w R S g) :
    Scaled A δ w (O.erase e ∪ R) (I ∪ S.erase e) (Contraction.join e f g) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  have he : (O.erase e ∪ R).card - 1 ≤ (O.card - 1) + (R.card - 1) := by
    rw [Finset.card_union_of_disjoint h₁,Finset.card_erase_of_mem ho]
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le he
  have hp : w (δ ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ bot_le hd
  refine ⟨_,Diagram.scale hp (Diagram.join e ho hi h₁ h₂ hu hv),?_⟩
  rw [join_scale,← pow_add,hn,pow_add,smul_smul]

theorem Scaled.internal (ho : e ∈ O) (hi : e ∈ I) (hc : 1 < O.card)
    (hf : Scaled A δ w O I f) :
    Scaled A δ w (O.erase e) (I.erase e) (loop e f) := by
  obtain ⟨u,hu,rfl⟩ := hf
  refine ⟨_,Diagram.loop e ho hi hu,?_⟩
  rw [loop_scale,smul_smul,← pow_succ,Finset.card_erase_of_mem ho]
  congr 2
  omega

theorem Scaled.closed (h : Closed A δ w) (hf : Scaled A δ w ∅ ∅ f) (x y : Labels D) :
    w (f x y) ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := hf
  simpa using h u hu x y

theorem Scaled.final [IsAlgClosed k] [CharZero k] (h : Closed A δ w)
    (hw : IsNonarchimedean w) (hd : δ ≠ 0) (hf : Scaled A δ w {e} {e} f)
    (x : Labels D) : Scaled A δ w ∅ ∅ (loop e f) := by
  obtain ⟨u,hu,rfl⟩ := hf
  refine ⟨_,Diagram.scalar (last_loop h hw hd hu x x),?_⟩
  funext y z
  simp only [Finset.card_singleton,Nat.sub_self,Finset.card_empty,Nat.zero_sub,pow_zero,one_smul]
  exact Supported.loop hu.supported e (by simp) (by simp)

end CatLib.Frobenius.Contraction
