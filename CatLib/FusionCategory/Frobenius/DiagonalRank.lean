/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:12:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArcKernel
public import CatLib.FusionCategory.Frobenius.IntervalCount

/-! # A uniform bound on the rank of every diagonal twist

Take the two intervals bounded by the diagonal and extend one of them
by one mark. The two fixed spaces are disjoint by packet detection.
The primitive omitting the new mark is independent of both spaces
together, by applying the short-to-long diagonal identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

open ArcIndex

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem two_arcs (size : 6 ≤ S.card) {a b : S} (lo : 2 ≤ idx b a) (hi : idx b a + 3 ≤ S.card) :
    2*S.card ≤ finrank ℂ (LinearMap.ker (F a b)) + 7 := by
  let k := idx b a
  have ne : b ≠ a := by rintro rfl; simp at lo
  have sum : k + idx a b = S.card := ArcIndex.complement b a ne
  change k + 3 ≤ S.card at hi
  change 2 ≤ k at lo
  let y := point b (k+1)
  let m := point b (k+2)
  let j := point b (k+3)
  have hy : idx b y = k+1 := at_point b (by omega)
  have hm : idx b m = k+2 := at_point b (by omega)
  have ay : CyclicGap a y := by
    have g := step b (k := k) (by omega) (by omega)
    rwa [show point b k = a from inj b (at_point b (by omega))] at g
  have ym : CyclicGap y m := step b (k := k+1) (by omega) (by omega)
  have mj : CyclicGap m j := step b (k := k+2) (by omega) (by omega)
  let P := segment a (idx a b)
  let Q := segment b (k+1)
  have mem (i) : i ∈ P ↔ i = b ∨ k ≤ idx b i := other b a i ne
  have cover (i) : i ∈ P ∨ i ∈ Q :=
    (le_total k (idx b i)).imp (fun h => (mem i).mpr (.inr h)) Nat.le_succ_of_le
  have pa : a ∈ P := (mem a).mpr (.inr le_rfl)
  have pb : b ∈ P := (mem b).mpr (.inl rfl)
  have py : y ∈ P := (mem y).mpr (.inr (by omega))
  have qa : a ∈ Q := Nat.le_succ k
  have qb : b ∈ Q := by show idx b b ≤ k+1; simp
  have qy : y ∈ Q := hy.le
  have inf : K P ⊓ K Q = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    apply w.packet_zero_next ay
    intro i l hl
    have lp : l ∈ P := by grind
    have lq : l ∈ Q := by grind
    exact (cover i).elim (fun t => hu.1 i l t lp) (fun t => hu.2 i l t lq)
  have strict : K P ⊔ K Q < LinearMap.ker (F a b) := by
    apply lt_iff_le_not_ge.mpr
    refine ⟨sup_le (fun _ h => h a b pa pb) (fun _ h => h a b qa qb),fun le => ?_⟩
    have yb : y ≠ b := by intro h; rw [h,start] at hy; omega
    have hit := (w.hit_next size ym mj).1
    obtain ⟨u,hu,t,ht,e⟩ := Submodule.mem_sup.mp (le (show v y ∈ LinearMap.ker (F a b)
      from w.support a b y ay.ne.symm yb))
    have long : F y b (v y) = 0 := by
      rw [← e,map_add,hu _ _ py pb,ht _ _ qy qb,add_zero]
    rcases hi.eq_or_lt with z|z
    · have h : j = b := by unfold j; rw [z,full]
      exact hit (by rwa [h])
    have hj : idx b j = k+3 := at_point b z
    have pj : j ∈ P := (mem j).mpr (.inr (by omega))
    have ext := extension_index (a := b) (r := r) w.ok size ym mj (by omega) (by omega) (by omega)
    refine ext.long_of_kill w.level w.ok w.size w.irr β w.localize w.fail v w.support ?_ hit long
    intro i hi
    have qi : i ∈ Q := by
      show idx b i ≤ k+1
      rcases hi with rfl|rfl <;> rw [at_point b (by omega)] <;> omega
    change F y i (F y j (v y)) = 0
    rw [← e,map_add,hu y j py pj,zero_add,← End.mul_apply,(w.rules.touch _ _ _).eq,
      End.mul_apply,ht y i qy qi,map_zero]
  have left := w.arc_bound size a (k := idx a b) (by omega) (by omega)
  have right := w.arc_bound size b (k := k+1) (by omega) (by omega)
  change 2*S.card ≤ finrank ℂ (K P) + 2*idx a b + 3 at left
  change 2*S.card ≤ finrank ℂ (K Q) + 2*(k+1) + 3 at right
  have := Submodule.finrank_lt_finrank_of_lt strict
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K P) (K Q)
  rw [inf,finrank_bot] at h
  omega

theorem diagonal_kernel (size : 6 ≤ S.card) (rank : 2*S.card ≤ finrank ℂ B + 6) (a b : S) :
    2*S.card ≤ finrank ℂ (LinearMap.ker (F a b)) + 7 := by
  have side (i j : S) (h : idx i j ≤ 1) : F i j = 0 := by
    rcases Nat.eq_zero_or_pos (idx i j) with e|p
    · have : i = j := inj i ((start i).trans e.symm)
      simp [this,delta,both_self]
    have z : point i 1 = j := inj i ((at_point i (by omega)).trans (by omega))
    have g := step i (k := 0) (by omega) (by omega)
    rw [show point i 0 = i from inj i ((at_point i (by omega)).trans (start i).symm),show 0+1 = (1 : ℕ) from rfl,z] at g
    exact w.side_next size g
  by_cases h : idx a b ≤ 1 ∨ idx b a ≤ 1
  · have e : F a b = 0 := h.elim (side a b) (fun t => (w.rules.symm a b).trans (side b a t))
    rw [e,LinearMap.ker_zero,finrank_top,finrank_prod,finrank_self]
    omega
  have ne : a ≠ b := by rintro rfl; simp at h
  have := ArcIndex.complement a b ne
  by_cases t : 3 ≤ idx a b
  · exact w.two_arcs size (by omega) (by omega)
  rw [w.rules.symm]
  exact w.two_arcs size (by omega) (by omega)

theorem diagonal_rank (size : 6 ≤ S.card) (rank : 2*S.card ≤ finrank ℂ B + 6) (a b : S) :
    2*S.card + finrank ℂ (LinearMap.range (B.ρ (T a b) - 1)) ≤ finrank ℂ B + 8 := by
  let U := LinearMap.range (B.ρ (T a b) - 1)
  let f : U →ₗ[ℂ] LinearMap.range (F a b) :=
    ((LinearMap.inl ℂ B ℂ).comp U.subtype).codRestrict _ (by
      rintro ⟨_,t,rfl⟩
      refine ⟨(t,0),?_⟩
      change (B.ρ _ t - (0 : ℂ) • β _,(0 : ℂ)) - (t,0) = (B.ρ _ t - t,0)
      simp)
  have fi : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg Prod.fst (congrArg Subtype.val e))
  have := LinearMap.finrank_le_finrank_of_injective fi
  have t := LinearMap.finrank_range_add_finrank_ker (F a b)
  rw [finrank_prod,finrank_self] at t
  have := w.diagonal_kernel size rank a b
  change 2*S.card + finrank ℂ U ≤ _
  omega

end WindowWitness

/-- A single twist with fewer than 2s-8 fixed directions suffices
for detection, without a bound on the ambient rank. -/
theorem joint_of_diagonal (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (ss : B.ρ.IsSemisimpleRepresentation) (a b : S)
    (small : finrank ℂ (LinearMap.ker (B.ρ (T a b) - 1)) + 8 < 2*S.card) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_simple_subrepresentations _ B ss
  intro C _ irr i inj eq γ hγ
  by_contra bad
  choose y hy using omitted C γ ok (by omega) hγ
  have w : WindowWitness C γ y := ⟨hr,ok,by omega,irr,hγ,bad,hy⟩
  have rank : 2*S.card ≤ finrank ℂ C + 6 := by
    by_contra! h
    exact bad (boundary_intervals hr ok size h C rfl inferInstance γ hγ)
  let U := LinearMap.ker (C.ρ (T a b) - 1)
  let f : U →ₗ[ℂ] LinearMap.ker (B.ρ (T a b) - 1) :=
    (i.comp U.subtype).codRestrict _ (by
      rintro ⟨u,hu⟩
      change B.ρ _ (i u) - i u = 0
      rw [← eq,← map_sub,show C.ρ _ u - u = 0 from hu,map_zero])
  have fi : Function.Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  have := LinearMap.finrank_le_finrank_of_injective fi
  have := w.diagonal_rank size rank a b
  have d := LinearMap.finrank_range_add_finrank_ker (C.ρ (T a b) - 1)
  unfold U at *
  omega

end CatLib.Frobenius.External.Chord
