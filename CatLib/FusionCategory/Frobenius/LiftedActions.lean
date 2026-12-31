/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:21:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftedMaps
public import CatLib.FusionCategory.Frobenius.RingSymmetries

/-! # Preserving the effective group of a lifted cover -/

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

/-- An action over the base, fixing powers of all the chosen coordinates. -/
structure Symmetries (m : ℕ) (F : Frames p r f U V Z)
    (ρ : G →* RingAut R) (φ : G →* RingAut K) : Prop where
  tame : (m:K) ≠ 0
  reduce : ∀ g x, r (ρ g x) = φ g (r x)
  stable : ∀ i, Stable φ (U i)
  fixed : ∀ i, (f i).val ∈ invariants ρ
  power : ∀ i j, (Z i j).val ^ m ∈ invariants ρ
  roots : ∀ i a, a^m = 1 → a ∈ U i

namespace Symmetries

variable (M : Symmetries m F ρ φ)

include M

theorem acts (g : G) : F.Map F (ρ g).toRingHom (Equiv.refl I) where
  weight i := M.fixed i g
  reduce i x h := (M.reduce g x).symm ▸ M.stable i g _ h
  coord i t := by
    let _ : NeZero (m:K) := ⟨M.tame⟩
    refine (F.atlas.chart i).torsion (m := m) (M.roots i)
      (Units.map (ρ g).toMonoidHom (Z i t)) (Z i t) (lifted F.red (F.chart i) t) ?_
    change (ρ g (Z i t).val)^m = _
    rw [← map_pow]
    exact M.power i t g

theorem local_stable (i : I) : Stable ρ (F.atlas.localRing i) :=
  fun g _ h => (M.acts g).local_map i h

variable [IsAdicComplete (Ideal.span {(p:R)}) R] (i : I)
    (onto : (F.atlas.localRing i).map r = U i)

theorem same (g h : G) (eq : ∀ a ∈ U i, φ g a = φ h a)
    (x : R) (hx : x ∈ F.atlas.localRing i) : ρ g x = ρ h x := by
  apply F.uniq i (ρ g).toRingHom (ρ h).toRingHom _ M.tame _ hx
  · intro x m
    change r (ρ g x) = r (ρ h x)
    rw [M.reduce,M.reduce,eq _ m]
  exact fun j => (M.power i j g).trans (M.power i j h).symm

include onto

theorem eq_iff (g h : G) :
    (M.local_stable i).action g = (M.local_stable i).action h ↔
    (M.stable i).action g = (M.stable i).action h :=
  (M.local_stable i).compare (M.stable i) r M.reduce onto (M.same i) g h

theorem group :
    ∃ e : (M.local_stable i).action.range ≃* (M.stable i).action.range,
      ∀ g, e ((M.local_stable i).action.rangeRestrict g) = (M.stable i).action.rangeRestrict g :=
  (M.local_stable i).equiv (M.stable i).action (M.eq_iff i onto)

theorem finite [Finite (M.stable i).action.range] :
    Finite (M.local_stable i).action.range := by
  obtain ⟨e,_⟩ := M.group i onto
  exact Finite.of_injective e e.injective

theorem integral [Finite (M.stable i).action.range]
    {D : Subring R} (eq : F.atlas.localRing i ⊓ invariants ρ = D)
    (hx : x ∈ F.atlas.localRing i) : IsIntegral D x := by
  have := M.finite i onto
  exact (M.local_stable i).integral (eq ▸ inf_le_left) eq hx

end Symmetries

end CatLib.Frobenius.External.Companion.Specialization
