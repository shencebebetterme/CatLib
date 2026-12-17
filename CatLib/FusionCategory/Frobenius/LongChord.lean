/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:07:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChordExtension
public import CatLib.FusionCategory.Frobenius.PacketFixed
public import CatLib.FusionCategory.Frobenius.ChainRank

/-! # A short twist forces the next longer twist to move a primitive -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage TwistQuotient groupCohomology Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S : Finset ℕ} {p q y m x z : S}
local notation "T" => bothEnds (S := S) n r
local notation "P" => orderedMoving (n := n) r 1 S

theorem Extension.long_of_kill (e : Extension n r y x z m p q)
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) (v : S → B × ℂ)
    (h : ∀ i j k, k ≠ i → k ≠ j → delta (homogeneous b) i j (v k) = 0)
    (kill : ∀ k, k = p ∨ k = q →
      delta (homogeneous b) y k (delta (homogeneous b) y x (v y)) = 0)
    (short : delta (homogeneous b) y x (v y) ≠ 0) :
    delta (homogeneous b) y z (v y) ≠ 0 := by
  intro zero
  let ρ := homogeneous b
  let A := T y x
  let u := v y
  let w := ρ A⁻¹ u - u
  have mem (i j : S) (hi : i ≠ y) (hj : j ≠ y) : T i j ∈ stabilizes ρ u :=
    sub_eq_zero.mp (h _ _ _ hi.symm hj.symm)
  have conj (g : P) (fix : A*g*A⁻¹ ∈ stabilizes ρ u) (base : g ∈ stabilizes ρ u) :
      g ∈ stabilizes ρ w := by
    have a := congrArg (ρ A⁻¹) (show ρ (A*g*A⁻¹) u = u from fix)
    rw [← End.mul_apply,← map_mul,← mul_assoc,inv_mul_cancel_left,map_mul,End.mul_apply] at a
    change ρ g (ρ A⁻¹ u - u) = ρ A⁻¹ u - u
    rw [map_sub,a,show ρ g u = u from base]
  have away (i k : S) (hi : i ≠ m) (hk : k = p ∨ k = q) : T i k ∈ stabilizes ρ w := by
    have comm : Commute (T i k) A := commute_of_separated ok (e.near k hk i hi)
    by_cases iy : i = y
    · subst i
      have two : (ρ (T y k) - 1) ((ρ A - 1) u) = 0 :=
        kill k hk
      have move : ρ (T y k) ((ρ A - 1) u) = (ρ A - 1) u := sub_eq_zero.mp two
      have eq : w = -ρ A⁻¹ ((ρ A - 1) u) := by
        rw [LinearMap.sub_apply,End.one_apply,map_sub,← End.mul_apply,← map_mul,inv_mul_cancel,
          map_one,End.one_apply,neg_sub]
      change ρ (T y k) w = w
      rw [eq,map_neg,← End.mul_apply,(comm.inv_right.map ρ).eq,End.mul_apply,move]
    apply conj _ _ (mem i k iy (e.out k hk).1)
    rw [comm.symm.eq,mul_inv_cancel_right]
    exact mem i k iy (e.out k hk).1
  have fixed (i : S) : packetStep n r p q i ∈ stabilizes ρ w := by
    by_cases im : i = m
    · subst i
      apply conj _ (e.push _ mem (sub_eq_zero.mp zero))
      have my : m ≠ y := e.middle_ne
      exact (stabilizes ρ u).mul_mem (mem m p my (e.out p (.inl rfl)).1)
        ((stabilizes ρ u).inv_mem (mem m q my (e.out q (.inr rfl)).1))
    exact (stabilizes ρ w).mul_mem (away _ _ im (.inl rfl))
      ((stabilizes ρ w).inv_mem (away _ _ im (.inr rfl)))
  have z := packet_fixed_next B hr ok size irr b hb bad e.packet w
    (show u.2 - u.2 = 0 from sub_self _) fixed
  have f : A ∈ stabilizes ρ u := by
    simpa only [inv_inv] using (stabilizes ρ u).inv_mem (show A⁻¹ ∈ stabilizes ρ u from
      sub_eq_zero.mp z)
  exact short (sub_eq_zero.mpr (show ρ A u = u from f))

theorem Extension.long (e : Extension n r y x z m p q)
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) (v : S → B × ℂ)
    (h : ∀ i j k, k ≠ i → k ≠ j → delta (homogeneous b) i j (v k) = 0)
    (c : S → ℂ) (rel : ∑ i, c i • v i = 0) (cy : c y ≠ 0)
    (short : delta (homogeneous b) y x (v y) ≠ 0) :
    delta (homogeneous b) y z (v y) ≠ 0 := by
  exact e.long_of_kill hr ok size irr b hb bad v h (fun k hk =>
    kill_two h (laws ok (homogeneous b) hr) rel cy (e.out k hk).2.1) short

end CatLib.Frobenius.External.Chord
