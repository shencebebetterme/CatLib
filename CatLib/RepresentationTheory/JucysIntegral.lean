/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:04:36 +08:00
-/
module

public import CatLib.Modular.FusionTraceInteger
public import CatLib.RepresentationTheory.ClassOperators
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Arithmetic of eigenvalues of finite group sums

An unweighted sum of finite group operators is integral over ℤ. If all
summands are involutions preserving a nonzero eigenspace, the trace
restricted to that eigenspace makes the eigenvalue rational as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.JucysMurphy
open Module End Polynomial
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k G V ι : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [Fintype ι]

theorem integral_group_sum (ρ : Representation k G V) (s : ι → G) :
    IsIntegral ℤ (∑ i, ρ (s i)) := by
  let a : ℤ[G] := ∑ i, MonoidAlgebra.single (s i) 1
  let h : ℤ[G] →+* Module.End k V := ρ.asAlgebraHom.toRingHom.comp
    (MonoidAlgebra.mapRingHom G (Int.castRingHom k))
  have e : h.toIntAlgHom a = ∑ i, ρ (s i) := by
    change h a = _
    simp [h,a,Representation.asAlgebraHom_single,MonoidAlgebra.mapRingHom_single]
  rw [← e]
  exact (Algebra.IsIntegral.isIntegral a).map h.toIntAlgHom

theorem integral_eigenvalue {T : Module.End k V} (h : IsIntegral ℤ T)
    {z : k} (e : T.HasEigenvalue z) : IsIntegral ℤ z := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨v,hv⟩ := e.exists_hasEigenvector
  refine ⟨p,hp,?_⟩
  change aeval T p = 0 at ep
  have d := aeval_apply_of_hasEigenvector (p := p.map (algebraMap ℤ k)) hv
  rw [aeval_map_algebraMap,ep,LinearMap.zero_apply,eval_map] at d
  exact (smul_eq_zero.mp d.symm).resolve_right hv.2

variable [CharZero k]

theorem int_of_rat {z : k} (h : IsIntegral ℤ z) (r : ∃ a : ℚ, (a:k) = z) :
    ∃ a : ℤ, (a:k) = z := by
  obtain ⟨a,rfl⟩ := r
  have ha : IsIntegral ℤ a := (isIntegral_algebraMap_iff (B := k)).mp (by simpa using h)
  obtain ⟨m,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  change (m:ℚ) = a at e
  rw [← e]
  exact ⟨m,by simp⟩

variable [IsAlgClosed k] [FiniteDimensional k V]

/-- Trace an eigenspace that is stable under each of the involutions. -/
theorem rational_of_commuting_sum (A : ι → Module.End k V)
    (sq : ∀ i, Function.Involutive (A i))
    (central : ∀ i, Commute (∑ j, A j) (A i)) {z : k}
    (e : (∑ i, A i).HasEigenvalue z) : ∃ a : ℚ, (a:k) = z := by
  let W := (∑ i, A i).eigenspace z
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr e
  let B (i : ι) : Module.End k W := (A i).restrict (p := W) (by
    intro v hv
    rw [show W = _ from rfl,mem_eigenspace_iff]
    rw [← Module.End.mul_apply,(central i).eq,Module.End.mul_apply,
      mem_eigenspace_iff.mp hv,map_smul])
  have rel : (∑ i, B i) = z • (1 : Module.End k W) := by
    ext v
    rw [LinearMap.sum_apply,Submodule.coe_sum]
    have h := mem_eigenspace_iff.mp v.property
    rw [LinearMap.sum_apply] at h
    exact h
  have tr := congrArg (LinearMap.trace k W) rel
  rw [map_sum,map_smul,LinearMap.trace_one,smul_eq_mul] at tr
  have hs (i : ι) : ∃ m : ℤ, (m:k) = LinearMap.trace k W (B i) :=
    BraidedFusionTrace.trace_int_of_involutive k _ fun w => Subtype.ext (sq i w.val)
  choose m hm using hs
  refine ⟨((∑ i, m i : ℤ) : ℚ) / finrank k W,?_⟩
  push_cast
  rw [div_eq_iff (by exact_mod_cast (finrank_pos (R := k) (M := W)).ne'),← tr]
  exact Finset.sum_congr rfl fun i _ => hm i

omit [CharZero k] in
theorem eigenvalue_difference {A B : Module.End k V} (h : Commute A B) {z : k}
    (e : (A - B).HasEigenvalue z) :
    ∃ a : k, A.HasEigenvalue a ∧ B.HasEigenvalue (a - z) := by
  let W := (A - B).eigenspace z
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr e
  let T : Module.End k W := A.restrict (p := W) (by
    intro v hv
    apply mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply,((Commute.refl A).sub_left h.symm).eq,
      Module.End.mul_apply,mem_eigenspace_iff.mp hv,map_smul])
  obtain ⟨a,ha⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have nz : v.val ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have ev : A v.val = a • v.val := congrArg Subtype.val hv.apply_eq_smul
  refine ⟨a,(Submodule.ne_bot_iff _).mpr ⟨v.val,mem_eigenspace_iff.mpr ev,nz⟩,
    (Submodule.ne_bot_iff _).mpr ⟨v.val,mem_eigenspace_iff.mpr ?_,nz⟩⟩
  have diff := mem_eigenspace_iff.mp v.property
  rw [LinearMap.sub_apply,ev,sub_eq_iff_eq_add] at diff
  rw [sub_smul,diff,add_sub_cancel_left]

end CatLib.JucysMurphy
