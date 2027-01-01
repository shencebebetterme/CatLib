/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:37:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.ResidueLimits

/-! # Residues of leading coefficients
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Shrinking
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Filter Topology
open scoped unitInterval
variable {α : Type} {u : Ultrafilter α} {V : ValuationSubring ℂ}
    {R : Type} [CommRing R] {D U T : Subring R}
    {l : α → I → T →+* ℂ} {aut : RingAut U}

open IsLocalRing
variable {x y : α → I → ℂ} {a b : ResidueField V}

theorem Residual.congr (r : Residual u V x a) (e : ∀ i t, x i t = y i t) :
    Residual u V y a := (show x = y from funext fun i => funext (e i)) ▸ r

theorem Residual.of_limit (c : Converges u x 0) : Residual u V x 0 :=
  ⟨0,map_zero _,c⟩

theorem Residual.const (t : V) : Residual u V (fun _ _ => t.val) (residue V t) :=
  ⟨t,rfl,fun _ => tendsto_const_nhds⟩

theorem Residual.one : Residual u V (fun _ _ => 1) 1 :=
  ⟨1,map_one _,fun _ => tendsto_const_nhds⟩

theorem Residual.mul (r : Residual u V x a) (s : Residual u V y b) :
    Residual u V (fun i t => x i t * y i t) (a * b) := by
  obtain ⟨v,rfl,rv⟩ := r
  obtain ⟨w,rfl,sw⟩ := s
  exact ⟨v*w,map_mul _ _ _,fun t => (rv t).mul (sw t)⟩

theorem Residual.sub (r : Residual u V x a) (s : Residual u V y b) :
    Residual u V (fun i t => x i t - y i t) (a - b) := by
  obtain ⟨v,rfl,rv⟩ := r
  obtain ⟨w,rfl,sw⟩ := s
  exact ⟨v-w,map_sub _ _ _,fun t => (rv t).sub (sw t)⟩

theorem Residual.unit (r : Residual u V x a) (nz : a ≠ 0) :
    ∃ v : V, v.val ≠ 0 ∧ v.val⁻¹ ∈ V ∧ residue V v = a ∧ Converges u x v.val := by
  obtain ⟨v,rfl,rv⟩ := r
  have m := (residue_ne_zero_iff_isUnit v).mp nz
  have e : v.val⁻¹ = (m.unit⁻¹ : Vˣ).val.val :=
    (eq_inv_of_mul_eq_one_left (congrArg Subtype.val m.val_inv_mul)).symm
  exact ⟨v,fun t => m.ne_zero (Subtype.ext t),e.symm ▸ (m.unit⁻¹ : Vˣ).val.property,rfl,rv⟩

theorem Residual.div (r : Residual u V x a) (s : Residual u V y b) (nz : b ≠ 0) :
    Residual u V (fun i t => x i t / y i t) (a / b) := by
  obtain ⟨v,rfl,rv⟩ := r
  obtain ⟨w,n,m,rfl,sw⟩ := s.unit nz
  refine ⟨v*⟨_,m⟩,?_,fun t => ?_⟩
  · rw [map_mul,div_eq_mul_inv]
    congr 1
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul]; exact
      (congrArg (residue V) (show (⟨_,m⟩ : V)*w = 1 from Subtype.ext (inv_mul_cancel₀ n))).trans (map_one _))
  simpa only [div_eq_mul_inv] using! (rv t).div (sw t) n

end CatLib.Frobenius.External.Companion.Specialization.Shrinking
