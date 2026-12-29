/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:16:26 +08:00
-/
module

public import CatLib.FusionCategory.Witt.IsingField

/-! # Dimension four and the sixteen Ising classes

Every class in the kernel of superization is represented by a minimal
extension of super vector spaces. Conversely a representative of dimension
four is either nonpointed of Ising type, or pointed and in the square part
of the two-primary group. The nonzero kernel classes all have minimal
dimension four.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory Signature.Pointed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Model k} {x : WittGroup k}
local notation "two" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)

/-- A pointed representative of dimension four belongs to the even Ising subgroup. -/
theorem ising_of_pointed_four (h : Presents x 4) : x ∈ isingSubgroup k := by
  have t : x ∈ pointedSquare k two := ⟨1,h⟩
  rw [← pointed_ising_intersection] at t
  exact t.1

theorem ising_of_four (h : fusionGlobalFPDim (C:=X.C) k = 4) :
    classOf X ∈ isingSubgroup k := by
  by_cases p : IsPointedTensorCategory (C:=X.C)
  · exact ising_of_pointed_four ⟨X,rfl,p,by simpa using h⟩
  exact Model.IsIsingType.mem (X:=X) ⟨h,p⟩

/-- Dimension four characterizes the classes in the kernel of superization. -/
theorem ising_iff_dimension_four :
    x ∈ isingSubgroup k ↔
      ∃ X : Model k, classOf X = x ∧ fusionGlobalFPDim (C:=X.C) k = 4 := by
  constructor
  · intro h
    rw [← SuperWitt.kernel_eq_isingSubgroup,AddMonoidHom.mem_ker,← SuperWitt.sVec_zero] at h
    obtain ⟨U,i,m,e⟩ :=
      (SuperWitt.baseChange_eq_classOf_iff_over (SuperWitt.sVec k) x).mp h
    have d := (SuperWitt.isMinimalExtension_iff (B:=SuperWitt.sVec k) (U:=U) i).mp m
    change 2 * fusionGlobalFPDim (C:=SVec k) k = _ at d
    exact ⟨U,e,by rw [← d,SVec.globalFPDim]; norm_num⟩
  rintro ⟨X,rfl,h⟩
  exact ising_of_four (X:=X) h

/-- Exactly the eight even residues can be realized by a metric group of order four. -/
theorem pointed_four_iff :
    Presents x 4 ↔ x ∈ isingSubgroup k ∧ x ∈ pointedSubgroup k := by
  constructor
  · exact fun h => ⟨ising_of_pointed_four h,presents_iff.mpr ⟨4,h⟩⟩
  rintro ⟨h,p⟩
  obtain ⟨X,rfl,d⟩ := ising_iff_dimension_four.mp h
  exact ⟨X,rfl,by
    by_contra np
    exact Model.IsIsingType.not_pointed_class (X:=X) ⟨d,np⟩ p,by simpa using d⟩

theorem ising_minimal_dimension (h : classOf X ∈ isingSubgroup k)
    (ne : classOf X ≠ 0) : 4 ≤ fusionGlobalFPDim (C:=X.C) k := by
  obtain ⟨Y,e,d⟩ := ising_iff_dimension_four.mp h
  have a := anisotropic_of_lt_eight_of_ne_zero (X:=Y) (by rw [d]; norm_num) (e.trans_ne ne)
  exact d.ge.trans ((anisotropic_iff_minimal_dimension Y).mp a X e)

/-- In the Ising subgroup the anisotropic representative has dimension one
for zero and four for every other class. -/
theorem ising_anisotropic_iff (h : classOf X ∈ isingSubgroup k) :
    IsCompletelyAnisotropic k X.C ↔
      fusionGlobalFPDim (C:=X.C) k = if classOf X = 0 then 1 else 4 := by
  split
  next z =>
    exact ⟨fun a => (class_eq_zero_of_anisotropic_iff (X:=X) a).mp z,
      fun d => anisotropic_of_lt_four (X:=X) (by rw [d];norm_num)⟩
  next ne =>
    refine ⟨fun a => ?_,fun d => anisotropic_of_lt_eight_of_ne_zero (X:=X)
      (by rw [d];norm_num) ne⟩
    obtain ⟨Y,e,d⟩ := ising_iff_dimension_four.mp h
    exact le_antisymm (((anisotropic_iff_minimal_dimension X).mp a Y e.symm).trans d.le)
      (ising_minimal_dimension (X:=X) h ne)

theorem ising_anisotropic_rank (h : classOf X ∈ isingSubgroup k)
    (a : IsCompletelyAnisotropic k X.C) :
    Nat.card (SimpleClass X.C) =
      if classOf X = 0 then 1 else if classOf X ∈ pointedSubgroup k then 4 else 3 := by
  have d := (ising_anisotropic_iff (X:=X) h).mp a
  split_ifs at d ⊢ with z p
  · have e := X.pointed_iff_nat_card.mp (pointed_one (V:=X) d)
    exact Nat.cast_injective (R:=ℝ) (by rw [← e,d,Nat.cast_one])
  · have q : IsPointedTensorCategory (C:=X.C) := by
      by_contra np
      exact Model.IsIsingType.not_pointed_class (X:=X) ⟨d,np⟩ p
    exact Nat.cast_injective (R:=ℝ) (by rw [← X.pointed_iff_nat_card.mp q,d];norm_num)
  exact Model.IsIsingType.rank (X:=X) ⟨d,fun q => p (pointed_mem (X:=X) q)⟩

end CatLib.Witt
