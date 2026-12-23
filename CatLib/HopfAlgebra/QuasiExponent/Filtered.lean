/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:26:59 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Convolution
public import CatLib.HopfAlgebra.QuasiExponent.NilpotentKernel

/-! # Quasi-exponents of filtered Hopf algebras -/

public section
namespace CatLib.SplitGrading
open HopfAlgebra Coalgebra WithConv HopfExponent QuasiExponent
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (p : SplitGrading k V)
    {t : Module.End k V}

theorem gr_end_pow (ht : p.Filtered p t) (n : ℕ) :
    p.Filtered p (t^n) ∧ p.gr p (t^n) = (p.gr p t)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨p.filtered_id,p.gr_id⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ⟨ih.1.comp ht,(p.gr_comp p p ht ih.1).trans (by rw [ih.2]; rfl)⟩

theorem gr_unipotent [FiniteDimensional k V] (ht : p.Filtered p t) (he : p.gr p t = 1) :
    IsNilpotent (t-1) := by
  have h (n : ℕ) (x : V) (hx : x ∈ p.stage n) : p.proj n ((t-1) x) = 0 := by
    rw [LinearMap.sub_apply,Module.End.one_apply,map_sub,← p.gr_proj p ht hx,he,
      Module.End.one_apply,sub_self]
  have aux (n : ℕ) (x : V) (hx : x ∈ p.stage n) : ((t-1)^(n+1)) x = 0 := by
    have hm : (t-1) x ∈ p.stage n := (p.stage n).sub_mem (ht _ _ hx) hx
    have hz := h _ _ hx
    induction n generalizing x with
    | zero =>
      rw [stage_zero] at hm
      rw [pow_one,← p.proj_same hm,hz]
    | succ n ih =>
      have ha : (t-1) x ∈ p.stage n := by
        rw [stage_succ] at hm
        obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hm
        rw [← e,map_add,p.proj_of_lt ha (Nat.lt_succ_self _),p.proj_same hb,zero_add] at hz
        rwa [← e,hz,add_zero]
      rw [pow_succ,Module.End.mul_apply]
      exact ih _ ha ((p.stage n).sub_mem (ht _ _ ha) ha) (h _ _ ha)
  obtain ⟨n,hn⟩ := p.bounded
  exact ⟨n+1,LinearMap.ext fun x => aux n x (hn.symm ▸ trivial)⟩

theorem gr_order [FiniteDimensional k V] [CharZero k] (ht : p.Filtered p t)
    {m : ℕ} (hm : 0 < m) (e : t^m = 1) : orderOf (p.gr p t) = orderOf t := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← (p.gr_end_pow ht _).2,pow_orderOf_eq_one]
    exact p.gr_id
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Near.torsion_eq k hm _ _ (one_pow _)
    · refine ⟨.one_right _,p.gr_unipotent (p.gr_end_pow ht _).1 ?_⟩
      rw [(p.gr_end_pow ht _).2,pow_orderOf_eq_one]
    · rw [pow_right_comm,e,one_pow]

end

universe u
variable {k H : Type u} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (p : SplitGrading k H)
    [p.IsFilteredAlgebra] [p.IsFilteredCoalgebra] [p.IsFilteredAntipode]
local notation "S" => antipode k (A := H)
local notation "T" => antipode k (A := p.Graded)
local instance finiteGraded : FiniteDimensional k p.Graded := inferInstanceAs (FiniteDimensional k H)

theorem gr_square_order : orderOf ((T)^2) = orderOf ((S)^2) := by
  have e := p.gr_end_pow p.antipode_filtered 2
  have h := p.gr_order e.1 (positive k H) (orderOf_dvd_iff_pow_eq_one.mp (square_order k H))
  rw [e.2] at h
  exact h

omit [p.IsFilteredAlgebra] [p.IsFilteredCoalgebra] [p.IsFilteredAntipode] [CharZero k] in
private theorem shift_formula {n : ℕ} (hn : 0 < n) (e : orderOf ((S)^2) ∣ n) :
    (shift k H).toLinearMap = ((S)^2)^(n-1) := by
  ext x
  have h := shift_cancel k H 1 x
  rw [pow_one,pow_one] at h
  have t := congrArg (fun z : H => (((S)^2)^(n-1)) z) h
  rw [← Module.End.mul_apply,← pow_succ,Nat.sub_add_cancel hn,
    orderOf_dvd_iff_pow_eq_one.mp e,Module.End.one_apply] at t
  exact t

theorem gr_shift : p.Filtered p (shift k H).toLinearMap ∧
    p.gr p (shift k H).toLinearMap = (shift k p.Graded).toLinearMap := by
  have h := square_order k H
  have e : orderOf ((T)^2) ∣ qexp k H := p.gr_square_order.symm ▸ h
  rw [shift_formula (positive k H) h,shift_formula (positive k H) e]
  have t := p.gr_end_pow p.antipode_filtered 2
  have w := p.gr_end_pow t.1 (qexp k H - 1)
  rw [t.2] at w
  exact w

theorem gr_power (n : ℕ) : p.Filtered p (power k H n).ofConv ∧
    p.gr p (power k H n).ofConv = (power k p.Graded n).ofConv := by
  induction n with
  | zero => exact ⟨p.conv_one_filtered p,p.gr_conv_one p⟩
  | succ n ih =>
    rw [power,power]
    have a := p.gr_shift.1.comp ih.1
    refine ⟨p.conv_filtered p p.filtered_id a,?_⟩
    rw [p.gr_conv p (f := toConv LinearMap.id) (g := toConv ((shift k H).toLinearMap ∘ₗ
      (power k H n).ofConv)) p.filtered_id a,
      ofConv_toConv,ofConv_toConv,p.gr_id,p.gr_comp p p ih.1 p.gr_shift.1,p.gr_shift.2,ih.2]

omit [p.IsFilteredAlgebra] [p.IsFilteredCoalgebra] [p.IsFilteredAntipode]
    [FiniteDimensional k H] [CharZero k] in
theorem gr_sub (a b : Module.End k H) : p.gr p (a-b) = p.gr p a - p.gr p b := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn p.part with
  | zero => simp
  | homogeneous x => simp only [LinearMap.sub_apply,gr_of_mem _ _ _ x.property,map_sub]
  | add _ _ ha hb => simp only [map_add,ha,hb]

/-- Etingof–Gelaki Lemma 4.2 for any exhaustive Hopf filtration,
using any splitting of its underlying vector space. -/
theorem gr_qexp : qexp k p.Graded = qexp k H := by
  have e (n : ℕ) : qexp k H ∣ n ↔ qexp k p.Graded ∣ n := by
    rw [convolution_test,convolution_test,p.gr_square_order]
    refine and_congr_right fun _ => p.gr_conv_nilpotent_iff p ?_ ?_
    · intro i x hx
      exact (p.stage i).sub_mem ((p.gr_power n).1 i x hx) (p.conv_one_filtered p i x hx)
    · rw [ofConv_sub,p.gr_sub,(p.gr_power n).2,p.gr_conv_one,ofConv_sub]
  exact Nat.dvd_antisymm ((e _).mp dvd_rfl) ((e _).mpr dvd_rfl)

variable {A : Type u} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

omit [p.IsFilteredAlgebra] [p.IsFilteredAntipode] in
/-- It suffices that the image contains filtration degree zero. -/
theorem filtered_qexp (i : A →ₐc[k] H) (hi : Function.Injective i)
    (h0 : p.stage 0 ≤ i.toLinearMap.range) :
    qexp k H = Nat.lcm (qexp k A) (orderOf ((S)^2)) := by
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (QuasiExponent.subalgebra k i hi) (square_order k H))
  generalize he : Nat.lcm _ _ = n
  have h : qexp k A ∣ n := he ▸ Nat.dvd_lcm_left _ _
  have d : orderOf ((S)^2) ∣ n := he ▸ Nat.dvd_lcm_right _ _
  obtain ⟨m,hm⟩ := (difference_test k A n).mp h
  refine (convolution_test k H n).mpr ⟨d,?_⟩
  have a : IsNilpotent ((power k H n - 1)^m) := by
    apply p.conv_nilpotent
    intro x hx
    obtain ⟨y,rfl⟩ := h0 hx
    have e := map_difference k i n m 0 y
    have t := difference_period k H d m 0
    rw [mul_zero,pow_zero,mul_one] at t
    rw [hm,LinearMap.zero_apply,map_zero,t] at e
    exact e
  obtain ⟨l,hl⟩ := a
  exact ⟨m*l, by rw [pow_mul,hl]⟩

omit [p.IsFilteredAlgebra] [p.IsFilteredCoalgebra] [p.IsFilteredAntipode] in
/-- Etingof–Gelaki Proposition 4.3. The degree-zero Hopf subalgebra
is presented by its inclusion. Only the coproduct grading is needed. -/
theorem graded_qexp (hΔ : p.Homogeneous (p.tensor p) (comul (R := k)))
    (i : A →ₐc[k] H) (hi : Function.Injective i) (h0 : i.toLinearMap.range = p.part 0) :
    qexp k H = Nat.lcm (qexp k A) (orderOf ((S)^2)) := by
  have : p.IsFilteredCoalgebra := ⟨p.filtered_of_homogeneous _ hΔ⟩
  exact p.filtered_qexp i hi (by rw [stage_zero,h0])

end CatLib.SplitGrading
