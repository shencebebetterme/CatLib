/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:23:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameSections

/-! # Specializing inertia on a lifted standard open -/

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

def Inert {A L : Type} [CommRing A] [CommRing L]
    (ψ : A →+* L) (σ : RingAut A) : Prop := ∀ x, ψ (σ x) = ψ x

namespace Symmetries

variable (M : Symmetries m F ρ φ) (i : I)
    (onto : (F.atlas.localRing i).map r = U i)

include onto in
theorem compatible (g : G) (x : F.atlas.localRing i) :
    residueMap r onto ((M.local_stable i).action g x) =
      (M.stable i).action g (residueMap r onto x) :=
  Subtype.ext (M.reduce g x.val)

include onto in
theorem specialize {L : Type} [CommRing L]
    (ψ : F.atlas.localRing i →+* L) (zero : (p:L) = 0)
    {g : G} (h : Inert ψ ((M.local_stable i).action g)) :
    ∃ θ : U i →+* L, Inert θ ((M.stable i).action g) := by
  obtain ⟨θ,e⟩ := residue_factor onto F.red (fun _ => F.atlas.local_drop i) ψ zero
  refine ⟨θ,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := residue_surj onto x
  rw [← M.compatible i onto g a,e,e,h a]

theorem fixes {L : Type} [Field L] (ψ : F.atlas.localRing i →+* L)
    (unit : (m:L) ≠ 0) {g : G} (h : Inert ψ ((M.local_stable i).action g))
    (j : J) (mem : (Z i j).val ∈ F.atlas.localRing i)
    (nz : ψ ⟨_,mem⟩ ≠ 0) : ρ g (Z i j).val = (Z i j).val := by
  let a : F.atlas.localRing i := ⟨_,mem⟩
  have t : ((M.local_stable i).action g a)^m = a^m := by
    rw [← map_pow]
    exact Subtype.ext (by simpa [a,Stable.act] using M.power i j g)
  exact congrArg Subtype.val (root_unique t (h a) nz unit)

variable [IsAdicComplete (Ideal.span {(p:R)}) R]

include onto in
/-- A field-valued point above the open, admitting a reduction on this chart.
Inertia reduces to inertia and fixes the root coordinates whenever they
are nonzero at the original point. -/
theorem inertia {L E : Type} [Field L] [Field E] (ψ : F.atlas.localRing i →+* L)
    (unit : (m:L) ≠ 0) (ξ : F.atlas.localRing i →+* E) (p0 : (p:E) = 0)
    (center : ∀ x y, ψ x = ψ y → ξ x = ξ y)
    (coords : ∀ j, ∃ mem : (Z i j).val ∈ F.atlas.localRing i, ψ ⟨_,mem⟩ ≠ 0)
    (free : ∀ g : G, (∀ j, φ g (r (Z i j).val) = r (Z i j).val) →
      ∀ θ : U i →+* E, Inert θ ((M.stable i).action g) → (M.stable i).action g = 1)
    {g : G} (h : Inert ψ ((M.local_stable i).action g)) :
    (M.local_stable i).action g = 1 := by
  obtain ⟨θ,t⟩ := M.specialize i onto ξ p0 (g := g) (fun x => center _ _ (h x))
  rw [← map_one (M.local_stable i).action,M.eq_iff i onto,map_one]
  apply free g _ θ t
  intro j
  obtain ⟨mem,nz⟩ := coords j
  rw [← M.reduce,M.fixes i ψ unit h j mem nz]

end Symmetries

end CatLib.Frobenius.External.Companion.Specialization
