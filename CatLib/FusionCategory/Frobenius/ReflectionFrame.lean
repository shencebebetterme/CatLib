/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:09:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LargeEigenspace
public import Mathlib.Tactic.Module

/-! # Reflection at the central vertex of a three-armed diagram

The three factored differences sum to (q − 1) times the identity.
On the kernel of the row map the new parameter is the inverse of q.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

structure Frame (V : Type) [AddCommGroup V] [Module ℂ V]
    (W : Fin 3 → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (q : ℂ) where
  u : ∀ i, W i →ₗ[ℂ] V
  v : ∀ i, V →ₗ[ℂ] W i
  balance : ∀ x, ∑ i, u i (v i x) = (q - 1) • x

namespace Frame
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin 3 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {q : ℂ} (F : Frame V W q)

def D (i : Fin 3) : End ℂ V := (F.u i).comp (F.v i)

def Stable (M : Submodule ℂ V) := ∀ i, ∀ x ∈ M, F.D i x ∈ M

def Simple := ∀ M, F.Stable M → M = ⊥ ∨ M = ⊤

structure Full : Prop where
  inj : ∀ i, Function.Injective (F.u i)
  onto : ∀ i, Function.Surjective (F.v i)

def row : (∀ i, W i) →ₗ[ℂ] V where
  toFun t := ∑ i, F.u i (t i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

def col : V →ₗ[ℂ] (∀ i, W i) := LinearMap.pi F.v

theorem row_col (x) : F.row (F.col x) = (q-1) • x := F.balance x

theorem row_single (i) (w : W i) : F.row (Pi.single i w) = F.u i w := by
  change ∑ j, F.u j (Pi.single i w j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

abbrev K := LinearMap.ker F.row

def liftArm (i) : W i →ₗ[ℂ] F.K :=
  (q⁻¹ • (F.col.comp (F.u i) - (q-1) • LinearMap.single ℂ W i)).codRestrict _ fun w => by
    change F.row (q⁻¹ • (F.col (F.u i w) - (q-1) • Pi.single i w)) = 0
    rw [map_smul,map_sub,row_col,map_smul,row_single,sub_self,smul_zero]

theorem lift_val (i) (w : W i) : (F.liftArm i w).val =
    q⁻¹ • (F.col (F.u i w) - (q-1) • Pi.single i w) := rfl

def reflect (nq : q ≠ 0) : Frame F.K W q⁻¹ where
  u := F.liftArm
  v i := (LinearMap.proj i).comp F.K.subtype
  balance t := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, (F.liftArm i (t.val i)).val = (q⁻¹-1) • t.val
    simp only [lift_val,← Finset.smul_sum,Finset.sum_sub_distrib,← map_sum,
      LinearMap.sum_single_apply]
    rw [show ∑ i, F.u i (t.val i) = 0 from t.property,map_zero]
    have h : q⁻¹ * q = 1 := inv_mul_cancel₀ nq
    rw [zero_sub,smul_neg,smul_smul,mul_sub,h,mul_one,← neg_smul,neg_sub]

theorem entries (nq : q ≠ 0) (i j) (w : W j) :
    (F.reflect nq).v i ((F.reflect nq).u j w) =
      q⁻¹ • (F.v i (F.u j w) - (q-1) • Pi.single j w i) := rfl

theorem no_line (s : F.Simple) (big : 1 < finrank ℂ V) (x : V)
    (h : ∀ i, ∃ c : ℂ, F.D i x = c • x) : x = 0 := by
  by_contra nx
  have st : F.Stable (Submodule.span ℂ {x}) := by
    intro i y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b,e⟩ := h i
    exact Submodule.mem_span_singleton.mpr ⟨a*b,by rw [map_smul,e,mul_smul]⟩
  have dim : finrank ℂ (Submodule.span ℂ {x}) = 1 := finrank_span_singleton nx
  rcases s _ st with e|e
  · rw [e,finrank_bot] at dim
    omega
  · rw [e,finrank_top] at dim
    omega

theorem col_inj (s : F.Simple) (big : 1 < finrank ℂ V) : Function.Injective F.col := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact F.no_line s big x fun i =>
    ⟨0,by change F.u i (F.col x i) = _; rw [hx,Pi.zero_apply,map_zero,zero_smul]⟩

variable [FiniteDimensional ℂ V]

theorem row_onto (s : F.Simple) (big : 1 < finrank ℂ V) : Function.Surjective F.row := by
  have all (i) (x : V) : F.D i x ∈ LinearMap.range F.row :=
    ⟨Pi.single i (F.v i x),F.row_single i _⟩
  rcases s _ (fun i x _ => all i x) with e|e
  · have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℂ V)
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact (hx (F.no_line s big x fun i => ⟨0,by simpa [e] using all i x⟩)).elim
  · exact LinearMap.range_eq_top.mp e

variable [∀ i, FiniteDimensional ℂ (W i)]

theorem dimensions (s : F.Simple) (big : 1 < finrank ℂ V) :
    finrank ℂ V + finrank ℂ F.K = ∑ i, finrank ℂ (W i) := by
  have e := F.row.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (F.row_onto s big),finrank_top,finrank_pi_fintype] at e
  exact e

omit [FiniteDimensional ℂ V] in
theorem parameter_ne_one (s : F.Simple) (big : 1 < finrank ℂ V)
    (drop : finrank ℂ F.K < finrank ℂ V) : q ≠ 1 := by
  intro e
  let L : V →ₗ[ℂ] F.K := F.col.codRestrict _ fun x => by
    rw [LinearMap.mem_ker,row_col,e,sub_self,zero_smul]
  exact drop.not_ge (LinearMap.finrank_le_finrank_of_injective (f := L)
    fun _ _ eq => F.col_inj s big (Subtype.mk.inj eq))

end Frame

end CatLib.Frobenius.Reflection
