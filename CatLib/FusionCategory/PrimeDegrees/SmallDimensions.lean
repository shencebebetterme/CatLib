/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:10:49 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.ExceptionalCenter

/-! # Solvability below 1800 and in odd dimension below 33075 -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C] {p : ℕ}
open FusionCenter

variable {n m : ℕ} (int : IsIntegralFusion (C := C) k)
  (tr : ∀ i : SimpleClass C, IsTensorInvertible i.rep → ∀ Y, Centralizes i.rep Y)
  (no : ¬ HasNontrivialTannakianSubcategory k C)
  (ex : Exceptional n) (dvd : m ∣ n)
  (size : fusionGlobalFPDim (C := C) k = m)
  (bound : ∀ i : SimpleClass C, ∀ d : ℕ, fusionFPDim k i.rep = d → d^2 ∣ n)
  (large : 2 < m)

include int tr no ex dvd size bound large in
theorem exceptional_contradiction (full : m = n → IsMugerNondegenerate C) : False := by
  let := SimpleClass.fintype k C
  obtain ⟨s⟩ := exceptional_center int tr no ex dvd size bound large
  let Z := (⊤ : ClosedSimpleClasses k C).centralizer
  have dim : Z.fpDim = 2 := by
    unfold Z
    rw [centralizer,property_top]
    exact s.center_dimension
  have ne : m ≠ n := by
    intro h
    have eq : Z = ClosedSimpleClasses.trivial k := (isMugerNondegenerate_iff_centralizer_top k).mp (full h)
    rw [eq,fpDim_trivial] at dim
    norm_num at dim
  have le : 2*m ≤ n := by
    obtain ⟨a,r⟩ := dvd
    have pos : 0 < n := by rcases ex with rfl|rfl|rfl|rfl <;> decide
    have two : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    nlinarith
  have even : 2 ∣ m := dvd_of_integral_natCast_div (K := ℝ) (by decide) (by
    simpa only [fpIndex,size,dim,Nat.cast_ofNat] using Z.fpIndex_isIntegral)
  obtain ⟨i,d,odd,di,out⟩ := s.exists_odd_simple_outside_center int (by rw [size]; exact_mod_cast large)
  have nz : d ≠ 1 := fun e => out (tr i
    (tensorInvertible_of_fusionFPDim_sq k i (by rw [di,e,Nat.cast_one,one_pow])))
  have lt := pair_bound s i (by rw [di]; exact_mod_cast nz)
  rw [size,di] at lt
  have b : 2*d^2 < m := by exact_mod_cast lt
  have pr := ex.odd_divisor (even.trans dvd) odd nz (bound i d di) (by omega)
  have gt : 2 < d := lt_of_le_of_ne pr.two_le (by rintro rfl; exact (by decide : ¬ Odd 2) odd)
  exact no_odd_power int tr no pr gt (by decide : 0 < 1) i (by rw [pow_one,di])

attribute [local instance] subBraided
include ex in
theorem exceptional_pointed [Fintype (SimpleClass C)] (nd : IsMugerNondegenerate C)
    (total : fusionGlobalFPDim (C := C) k = n)
    (no : ¬ HasNontrivialTannakianSubcategory k C) :
    IsPointedTensorCategory (C := (invertibles k C).centralizer.Category) := by
  let P := invertibles k C
  let T := P.centralizer
  have h : IsWeaklyIntegralFusion (C := C) k := ⟨n,by rw [total,Int.cast_natCast]⟩
  have eq : T.property = adjointSubcategory (⊤ : ObjectProperty C) := by
    unfold T P
    rw [centralizer,centralizerClasses_property,invertibles_property,
      (adjoint_pointed_centralizers (k := k) nd).2]
  have a : IsIntegralFusion (C := T.Category) k := by
    intro Y
    rw [T.fpDim_obj]
    exact (integralClasses_iff k _).mp (h.adjoint_le_integral k _ (eq ▸ Y.property))
  obtain ⟨r,_,d⟩ := a.globalFPDim_nat
  by_cases big : 2 < r
  · have dvd' : r ∣ n := by
      have mul := P.fpDim_mul_centralizer_of_ambient_nondegenerate nd
      rw [total,show P.centralizer.fpDim = _ from d,
        fpDim_eq_card_of_invertible k P (fun _ z => z),mul_comm] at mul
      exact ⟨_,by exact_mod_cast mul.symm⟩
    have full (e : r = n) : IsMugerNondegenerate T.Category := by
      apply T.nondegenerate_iff_inf_centralizer.mpr
      have top : T = ⊤ := by
        by_contra ne
        have lt := strictMono_fpDim (lt_top_iff_ne_top.mpr ne)
        rw [fpDim_top,total,show T.fpDim = _ from d,e] at lt
        exact lt.false
      rw [top,top_inf_eq]
      exact (isMugerNondegenerate_iff_centralizer_top k).mp nd
    have b (i : SimpleClass T.Category) (d : ℕ) (t : fusionFPDim k i.rep = d) : d^2 ∣ n := by
      rw [T.fpDim_obj,fusionFPDim_iso k (T.underlyingRepIso i).symm] at t
      exact square_dvd nd total _ (by rw [t,Nat.cast_pow])
    exact (exceptional_contradiction a (P.transparent_invertibles_in_centralizer le_rfl)
      (fun t => no (t.map { F := T.property.ι, ff := T.property.fullyFaithfulι }))
      ex dvd' d b big full).elim
  · exact a.pointed_of_small (by rw [d]; exact_mod_cast (show r < 4 by omega))

set_option maxHeartbeats 1800000

theorem small_solvable (X : Witt.Model k) (n : ℕ) (small : SmallOrder n)
    (total : fusionGlobalFPDim (C := X.C) k = n) : IsSolvableFusion k X.C := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    let := SimpleClass.fintype k X.C
    have pos : 0 < n := by
      have lo := one_le_fusionGlobalFPDim k X.C
      rw [total] at lo
      exact_mod_cast lo
    rcases small_order_cases pos small with ex | ⟨p,q,a,b,hp,hq,dv⟩
    · change Exceptional n at ex
      by_cases tan : HasNontrivialTannakianSubcategory k X.C
      · obtain ⟨D,c,s,t,gt,⟨i⟩⟩ := tan
        let := SimpleClass.fintype k D
        obtain ⟨G,g,f,j,eq⟩ := Deequivariantization.present (tannakian_image i t)
        have dim := gt.trans_eq (FusionImage.fpDim k i.F i.ff).symm
        rw [← eq,image_dim] at dim
        obtain ⟨m,d,e⟩ := reduction_order (X := X) j total
        have gtG : 1 < Nat.card G := by exact_mod_cast dim
        have mp : 1 ≤ m := by
          have h := one_le_fusionGlobalFPDim k (reduce (X := X) j).C
          rw [d] at h
          exact_mod_cast h
        have lt : m < n := by
          rw [e]
          exact lt_mul_of_one_lt_left mp (one_lt_pow₀ gtG (by decide))
        have sm : SmallOrder m := by
          rcases small with s|⟨s,r⟩
          · exact Or.inl (lt.trans s)
          · rw [e,Nat.odd_mul] at s
            exact Or.inr ⟨s.2,lt.trans r⟩
        let := ex.solvable G ⟨m,e⟩
        exact lift_solvable (X := X) j (ih m lt _ sm d)
      · have pt := exceptional_pointed ex X.nd total tan
        have nil := (invertibles k X.C).centralizer.nilpotent_of_adjoint_le
          (nilpotent_of_pointed (k := k) pt) (by
            rw [centralizer,centralizerClasses_property,invertibles_property,
              (adjoint_pointed_centralizers (k := k) X.nd).2])
        have tower := ClosedSimpleClasses.cyclic_tower nil (⊤ : ClosedSimpleClasses k X.C)
        rw [property_top] at tower
        exact solvable_of_cyclicallyNilpotent tower
    · exact solvable_of_square_bound hp hq X total dv

/-- Natale, Theorem 8.1, with solvability as the conclusion. -/
theorem below_1800 (nd : IsMugerNondegenerate C) (w : IsWeaklyIntegralFusion (C := C) k)
    (lt : fusionGlobalFPDim (C := C) k < 1800) : IsSolvableFusion k C := by
  obtain ⟨z,e⟩ := w
  have pos : 1 ≤ z := by exact_mod_cast (e ▸ one_le_fusionGlobalFPDim k C)
  have h : fusionGlobalFPDim (C := C) k = z.toNat :=
    e.trans (by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z)).symm)
  rw [h] at lt
  exact small_solvable (Witt.ofCategory k C nd) _ (Or.inl (by exact_mod_cast lt)) h

theorem weak_below_1800 (nd : IsMugerNondegenerate C) (w : IsWeaklyIntegralFusion (C := C) k)
    (lt : fusionGlobalFPDim (C := C) k < 1800) : IsWeaklyGroupTheoreticalFusion k C :=
  weaklyGroupTheoretical_of_solvable k (below_1800 nd w lt)

/-- Natale, Theorem 8.2. -/
theorem odd_below_33075 (nd : IsMugerNondegenerate C)
    (total : fusionGlobalFPDim (C := C) k = n) (odd : Odd n) (lt : n < 33075) :
    IsSolvableFusion k C :=
  small_solvable (Witt.ofCategory k C nd) n (Or.inr ⟨odd,lt⟩) total

end CatLib.PrimeDegrees
