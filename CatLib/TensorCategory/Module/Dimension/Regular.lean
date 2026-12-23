/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:07:22 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Product

/-! # Normalized Frobenius–Perron dimensions on module categories

The regular class has coefficient d(S) on the projective cover of S.
Requiring the dimension of that class to be the global dimension fixes
the scale of d. The FP dimension of [m,n] then equals d(m)d(n).
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleWeight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory ModuleInternalHom
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe v
variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category.{v} C]
    [Category.{v} M] [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- The normalization of §2.6 of Etingof–Gelaki. -/
structure Normalized (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
    [MonoidalLeftAction C M] (d : M → ℝ) : Prop extends Positive k C d where
  total : ∀ [Fintype (SimpleClass M)] (Q : SimpleProjectiveCovers M),
    globalFPDim k C = ∑ j : SimpleClass M, d (Q.obj j) * d j.rep

theorem exists_normalized (tr : TransitiveAction C M) (nz : ∃ m : M, ¬ IsZero m) :
    ∃ d : M → ℝ, Normalized k C d := by
  obtain ⟨m,hm⟩ := nz
  choose H h using fun n => exists_rep (C := C) k m n
  let t := fun n => (h n).some
  let a := positive_internal k t tr hm
  let r := Real.sqrt (fpDim k (H m))
  have p : 0 < r := Real.sqrt_pos.2 (end_pos k t hm)
  refine ⟨fun n => fpDim k (H n) / r, {
    iso := fun e => congrArg (· / r) (a.iso e)
    zero := fun z => by rw [a.zero z, zero_div]
    le := fun S e => by rw [← add_div]; exact div_le_div_of_nonneg_right (a.le S e) p.le
    act := fun X n => by rw [a.act,mul_div_assoc]
    pos := fun h => div_pos (a.pos h) p
    add := fun S e => by rw [a.add S e, add_div]
    total := ?_ }⟩
  intro _ Q
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  apply (eq_div_iff (mul_pos p p).ne').mpr
  rw [show r * r = fpDim k (H m) from Real.mul_self_sqrt (end_pos k t hm).le]
  exact normalization k t Q (ModuleWeight.exact k tr)

variable {k} {d : M → ℝ} (a : Normalized k C d) (tr : TransitiveAction C M)
include a tr

/-- The regular action matrix in projective and simple coordinates. -/
theorem Normalized.internal_dim {m n : M} (hm : ¬ IsZero m)
    {X : C} (x : ModuleInternalHom C m n X) : fpDim k X = d m * d n := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (SimpleClass M)
  choose H h using fun y => exists_rep (C := C) k m y
  let t := fun y => (h y).some
  obtain ⟨r,q⟩ := proportional (internal k t) a.toPositive tr
  have p : 0 < r := pos_of_mul_pos_left ((q m) ▸ end_pos k t hm) (a.pos hm).le
  let Q := SimpleProjectiveCovers.choose k M
  have total := normalization k t Q (ModuleWeight.exact k tr)
  simp_rw [q] at total
  have eq : globalFPDim k C * (r * d m) = r * r * globalFPDim k C := by
    refine total.trans ?_
    conv_rhs => rw [a.total Q,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have g := QuasiTensorStructure.global_dimension_pos (D := C) k
  have er : r = d m := mul_left_cancel₀ (mul_pos g p).ne' (by
    calc
      _ = r * r * globalFPDim k C := by ring
      _ = _ := by rw [← eq]; ring)
  rw [fpDim_iso k (x.uniqueUpToIso (t n)),q,er]

theorem Normalized.unique {b : M → ℝ} (h : Normalized k C b) : d = b := by
  funext m
  by_cases z : IsZero m
  · rw [a.zero z,h.zero z]
  obtain ⟨X,⟨x⟩⟩ := exists_rep (C := C) k m m
  nlinarith [a.internal_dim tr z x,h.internal_dim tr z x,a.pos z,h.pos z]

end CatLib.ModuleWeight
