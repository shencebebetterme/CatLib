/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:54:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RadialLoops

/-! # Noncolliding reductions of base configurations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open scoped unitInterval
variable {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ}

open Shrinking Filter

def UnitAt (V : ValuationSubring ℂ) (z : ℂ) : Prop := z ≠ 0 ∧ z ∈ V ∧ z⁻¹ ∈ V

theorem UnitAt.one (V) : UnitAt V 1 := ⟨one_ne_zero,V.one_mem,by simp⟩

theorem UnitAt.neg {z} (h : UnitAt V z) : UnitAt V (-z) :=
  ⟨neg_ne_zero.mpr h.1,V.toSubring.neg_mem h.2.1,by rw [inv_neg]; exact V.toSubring.neg_mem h.2.2⟩

theorem UnitAt.residue (x : V) (ne : IsLocalRing.residue V x ≠ 0) : UnitAt V x.val := by
  obtain ⟨y,h⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp ne).exists_left_inv
  have e : y.val * x.val = 1 := congrArg Subtype.val h
  exact ⟨right_ne_zero_of_mul_eq_one e,x.2,(eq_inv_of_mul_eq_one_left e) ▸ y.property⟩

structure Good (V : ValuationSubring ℂ) (a : Ordered n) : Prop where
  value : ∀ i, UnitAt V (a.val i)
  diff : ∀ i j, i ≠ j → UnitAt V (a.val i - a.val j)

theorem Good.relabel {a : Ordered n} (h : Good V a) (s : Equiv.Perm (Fin n)) :
    Good V (PlaneConfiguration.relabel s a) :=
  ⟨fun i => h.value (s i),fun i j e => h.diff (s i) (s j) (s.injective.ne e)⟩

theorem good_origin {p : ℕ} (prime : p.Prime) (zero : (p:IsLocalRing.ResidueField V) = 0)
    (large : n < p) : Good V (origin n).val := by
  let F := IsLocalRing.ResidueField V
  have : CharP F p := (CharP.charP_iff_prime_eq_zero prime).mpr zero
  let v (i : Fin n) : V := i.val + 1
  have nz (i : Fin n) : IsLocalRing.residue V (v i) ≠ 0 := by
    simp only [v,map_natCast,← Nat.cast_succ]
    exact fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
      (lt_of_le_of_lt i.isLt large) ((CharP.cast_eq_zero_iff F p _).mp e)
  have diff (i j : Fin n) (ne : i ≠ j) : IsLocalRing.residue V (v i - v j) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    simp only [v,map_add,map_natCast,map_one,ne_eq,add_left_inj]
    exact fun e => ne (Fin.ext (CharP.natCast_injOn_Iio F p
      (i.isLt.trans large) (j.isLt.trans large) e))
  have eq (i) : (origin n).val.val i = (v i).val := by
    change (i.val:ℂ) + 1 = _
    simp [v]
  exact ⟨fun i => by rw [eq]; exact UnitAt.residue _ (nz i),
    fun i j ne => by rw [eq,eq]; exact UnitAt.residue _ (diff i j ne)⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
