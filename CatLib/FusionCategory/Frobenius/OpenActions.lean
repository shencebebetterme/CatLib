/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:27:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartInertia
public import CatLib.FusionCategory.Frobenius.CommonOpen

/-! # Deck transformations on the common open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S T : Subring K} {x y : R} {m n : ℕ}
variable {J I : Type} [Fintype J] {z : J → R} {Z : I → J → Rˣ} {f : I → Rˣ}
    {U : I → Subring K} {V : I → I → Subring K}
variable [IsDomain R] [CharZero R] {U' : I → Subring K} {V' : I → I → Subring K}
    {Z' : I → J → Rˣ} {f' : I → Rˣ}
variable {G : Type} [Group G] {ρ : G →* RingAut R} {φ : G →* RingAut K}
    {F : Frames p r f U V Z}
    {B k : Type} [CommRing B] [Field k] [Algebra k K] {e : B →+* R}

namespace Symmetries

variable (M : Symmetries m F ρ φ)
include M

theorem stable_open : Stable ρ F.atlas.openRing := by
  intro g
  suffices F.atlas.openRing ≤ F.atlas.openRing.comap (ρ g).toRingHom from fun _ h => this h
  exact iSup_le fun i _ h => F.atlas.local_le i (M.local_stable i g _ h)

theorem compare_open (i : I) (g h : G) :
    M.stable_open.action g = M.stable_open.action h ↔
    (M.local_stable i).action g = (M.local_stable i).action h := by
  rw [Stable.eq_iff,Stable.eq_iff]
  refine ⟨fun m x hx => m x (F.atlas.local_le i hx),fun eq x hx => ?_⟩
  obtain ⟨u,_,_,a,b⟩ := F.atlas.clear (algebraMap ℤ R) i hx
  have v := eq _ b
  rw [map_mul,map_mul,eq u.val a] at v
  exact mul_left_cancel₀ (u.isUnit.map (ρ h)).ne_zero v

variable [IsAdicComplete (Ideal.span {(p:R)}) R] (i : I)
    (onto : (F.atlas.localRing i).map r = U i)

include onto

theorem open_group :
    ∃ α : M.stable_open.action.range ≃* (M.stable i).action.range,
      ∀ g, α (M.stable_open.action.rangeRestrict g) = (M.stable i).action.rangeRestrict g :=
  M.stable_open.equiv _ fun g h => (M.compare_open i g h).trans (M.eq_iff i onto g h)

theorem open_finite [Finite (M.stable i).action.range] : Finite M.stable_open.action.range := by
  obtain ⟨α,_⟩ := M.open_group i onto
  exact Finite.of_injective α α.injective

end Symmetries

structure OpenRoots (m : ℕ) (e : B →+* R) (f : I → Rˣ) (Z : I → J → Rˣ) : Prop where
  direct : ∀ i j, (Z i j).val ^ m ∈ baseRing e f i
  inverse : ∀ i j, ((Z i j)⁻¹).val ^ m ∈ openBase e f

theorem OpenRoots.nonzero {L : Type} [Field L] (h : OpenRoots m e f Z)
    (base : FixedBase k F.atlas e (invariants ρ)) (t : (m:K) ≠ 0)
    (ψ : F.atlas.openRing →+* L) (i : I) (j : J) :
    ∃ mem : (Z i j).val ∈ F.atlas.localRing i,
      ψ (Subring.inclusion (F.atlas.local_le i) ⟨_,mem⟩) ≠ 0 := by
  let x : F.atlas.openRing :=
    Subring.inclusion (F.atlas.local_le i)
      ⟨_,F.local_coord i j t (base.le_local i (h.direct i j))⟩
  let y : F.atlas.openRing := ⟨_,base.open_sub (h.inverse i j)⟩
  have eq : x^m * y = 1 := Subtype.ext (by
    change (Z i j).val^m * ((Z i j)⁻¹).val^m = 1
    rw [← mul_pow,Units.mul_inv,one_pow])
  refine ⟨F.local_coord i j t (base.le_local i (h.direct i j)),?_⟩
  change ψ x ≠ 0
  intro z
  have q := congrArg ψ eq
  rw [map_mul,map_pow,map_one,z,zero_pow (show m ≠ 0 by
    rintro rfl; exact t (Nat.cast_zero)),zero_mul] at q
  exact zero_ne_one q

end CatLib.Frobenius.External.Companion.Specialization
