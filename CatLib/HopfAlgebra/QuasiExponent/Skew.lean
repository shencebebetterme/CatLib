/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:39:52 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Pointed
public import CatLib.HopfAlgebra.AssociatedGraded.Convolution
public import CatLib.HopfAlgebra.SkewGeneration

/-! # The quasi-exponent from a skew-primitive presentation -/

public section
namespace CatLib.SkewGeneration
open HopfAlgebra Coalgebra WithConv QuasiExponent HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {G : Submonoid (GroupLike k H)}
    (gen : generated G = ⊤)
local notation "S" => antipode k (A := H)
local notation "N" => Monoid.exponent (GroupLike k H)
include gen

theorem square_order : orderOf ((S)^2) ∣ (N) := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  ext x
  obtain ⟨n,hx⟩ := exhaustive gen x
  change Degree G n x at hx
  change (((S)^2)^(N)) x = x
  induction hx with
  | torus g _ => exact square_grouplike k H g _
  | skew g h _ _ hx => exact skew_fixed k H g h hx
  | zero => exact map_zero _
  | add _ _ a b => rw [map_add,a,b]
  | smul _ _ a => rw [map_smul,a]
  | @mul _ _ x y _ _ a b =>
    have e (j : ℕ) : (((S)^2)^j) (x*y) = (((S)^2)^j) x * (((S)^2)^j) y := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,Module.End.mul_apply,ih]
        exact (square k H).map_mul _ _
    rw [e,a,b]
  | mono _ _ a => exact a

theorem quasi_exponent [FiniteDimensional k H] [CharZero k] :
    qexp k H = (N) := by
  refine Nat.dvd_antisymm ((convolution_test k H _).mpr
    ⟨square_order gen,(splitting gen).conv_nilpotent ?_⟩) (group_dvd k H)
  rw [stages]
  intro x hx
  have hs := stage_zero_le hx
  clear hx
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,hg,rfl⟩ := hy
    change (power k H (N) - 1).ofConv g.val = 0
    rw [ofConv_sub,LinearMap.sub_apply,groupLike_power k H g.isGroupLikeElem_val,
      ← GroupLike.val_pow,Monoid.pow_exponent_eq_one,GroupLike.val_one,
      LinearMap.convOne_apply,g.isGroupLikeElem_val.counit_eq_one,map_one,sub_self]
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | smul _ _ _ a => rw [map_smul,a,smul_zero]

omit gen in
theorem exponent_iff [FiniteDimensional k H] [CharZero k]
    {ι : Type*} (g : ι → GroupLike k H)
    (h : generated (Submonoid.closure (Set.range g)) = ⊤)
    (c : ∀ i j, Commute (g i) (g j)) (n : ℕ) :
    qexp k H ∣ n ↔ ∀ i, (g i).val ^ n = 1 := by
  rw [quasi_exponent h,Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro a i; rw [← GroupLike.val_pow,a,GroupLike.val_one]
  · intro a x
    have e (u v : GroupLike k H) : Commute u v := by
      induction groupLike_mem h u using Submonoid.closure_induction with
      | one => exact .one_left _
      | mul _ _ _ _ b d => exact b.mul_left d
      | mem _ b =>
        obtain ⟨i,rfl⟩ := b
        induction groupLike_mem h v using Submonoid.closure_induction with
        | one => exact .one_right _
        | mul _ _ _ _ b d => exact b.mul_right d
        | mem _ b => obtain ⟨j,rfl⟩ := b; exact c _ _
    induction groupLike_mem h x using Submonoid.closure_induction with
    | one => exact one_pow _
    | mul u v _ _ b d => rw [(e u v).mul_pow,b,d,one_mul]
    | mem _ b =>
      obtain ⟨i,rfl⟩ := b
      exact GroupLike.val_injective ((GroupLike.val_pow _ _).trans (a i))

end CatLib.SkewGeneration
