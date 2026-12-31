/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:04:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartRatios
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Recognizing principal opens from a finite list of ratios -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

variable {R : Type} [CommRing R] {P D S : Subring R} {d : Rˣ}

def powers (P : Subring R) (d : Rˣ) (h : d.val ∈ P) : Subring R where
  carrier := {x | ∃ n : ℕ, d.val ^ n * x ∈ P}
  one_mem' := ⟨0,by simp⟩
  zero_mem' := ⟨0,by simp⟩
  neg_mem' := by
    rintro x ⟨n,m⟩
    exact ⟨n,by rw [mul_neg]; exact P.neg_mem m⟩
  add_mem' := by
    rintro x y ⟨n,m⟩ ⟨l,t⟩
    refine ⟨n+l,?_⟩
    rw [mul_add,pow_add,mul_right_comm,mul_assoc _ _ y]
    exact P.add_mem (P.mul_mem m (P.pow_mem h l)) (P.mul_mem (P.pow_mem h n) t)
  mul_mem' := by
    rintro x y ⟨n,m⟩ ⟨l,t⟩
    exact ⟨n+l,by rw [pow_add,mul_mul_mul_comm]; exact P.mul_mem m t⟩

structure Principal (P D : Subring R) (d : Rˣ) : Prop where
  le : P ≤ D
  mem : d.val ∈ P
  inv : (d⁻¹).val ∈ D
  clear : ∀ x ∈ D, ∃ n : ℕ, d.val ^ n * x ∈ P

namespace Principal

theorem contains (h : Principal P D d) (le : P ≤ S) (inv : (d⁻¹).val ∈ S) :
    D ≤ S := by
  intro x hx
  obtain ⟨n,t⟩ := h.clear x hx
  have m := S.mul_mem (S.pow_mem inv n) (le t)
  rwa [← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul] at m

theorem inversion {v : Rˣ} (a : v.val ∈ unscale P D P) (b : (v⁻¹).val ∈ D) :
    (v⁻¹).val ∈ unscale P D P := by
  obtain ⟨u,hu,hi,_,m⟩ := a
  exact ⟨u*v,m,by rw [mul_inv_rev]; exact D.mul_mem b hi,m,by
    rw [← Units.val_mul,mul_inv_cancel_right]; exact hu⟩

theorem of_ratios {I : Type} [Fintype I] (f : I → R) (sub : P ≤ D)
    (gen : ∀ S : Subring R, P ≤ S → (∀ i, f i ∈ S) → D ≤ S)
    (clear : ∀ i, f i ∈ unscale P D P) :
    ∃ d, Principal P D d := by
  choose a ha hi _ m using clear
  let d := ∏ j, a j
  have hd : d.val ∈ P := by
    unfold d
    rw [Units.coe_prod]
    exact P.prod_mem fun j _ => ha j
  have hinv : (d⁻¹).val ∈ D := by
    unfold d
    rw [← Finset.prod_inv_distrib,Units.coe_prod]
    exact D.prod_mem fun j _ => hi j
  refine ⟨d,sub,hd,hinv,gen (powers P d hd) (fun x hx => ⟨0,by simpa⟩) ?_⟩
  intro j
  refine ⟨1,?_⟩
  unfold d
  rw [pow_one,← Finset.mul_prod_erase _ a (Finset.mem_univ j),Units.val_mul,mul_right_comm,
    Units.coe_prod]
  exact P.mul_mem (m j) (P.prod_mem fun t _ => ha t)

theorem of_larger (h : Principal P D d) {T : Subring R} (lo : P ≤ S) (hi : S ≤ T)
    (inc : D ≤ T) (gen : ∀ U : Subring R, S ≤ U → D ≤ U → T ≤ U) : Principal S T d := by
  refine ⟨hi,lo h.mem,inc h.inv,gen (powers S d (lo h.mem)) ?_ ?_⟩
  · exact fun x hx => ⟨0,by simpa⟩
  intro x hx
  obtain ⟨n,t⟩ := h.clear x hx
  exact ⟨n,lo t⟩

end Principal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
