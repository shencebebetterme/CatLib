/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:27:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OpenActions
public import CatLib.FusionCategory.Frobenius.ProjectiveCenter

/-! # Lifting freeness off the boundary through a proper family of charts -/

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

def FreeOn {S : Subring R} (a : Stable ρ S) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L], (m:L) ≠ 0 → ∀ (ψ : S →+* L) (g : G),
    Inert ψ (a.action g) → a.action g = 1

namespace Symmetries

def Free (M : Symmetries m F ρ φ) : Prop :=
  ∀ (i : I) (E : Type) [Field E], (p:E) = 0 →
    ∀ g : G, (∀ j, φ g (r (Z i j).val) = r (Z i j).val) →
      ∀ θ : U i →+* E, Inert θ ((M.stable i).action g) → (M.stable i).action g = 1

variable [Finite I] [Nonempty I] [IsLocalRing B]
    [IsAdicComplete (Ideal.span {(p:R)}) R]

theorem open_free (M : Symmetries m F ρ φ) (free : M.Free)
    (base : FixedBase k F.atlas e (invariants ρ)) (nu : ¬ IsUnit (p:B))
    (h : OpenRoots m e f Z) (sur : ∀ i, (F.atlas.localRing i).map r = U i)
    (int : ∀ i, ∀ x ∈ F.atlas.localRing i, IsIntegral (baseRing e f i) x) :
    FreeOn M.stable_open m := by
  intro L _ u ψ g fix
  obtain ⟨i,E,field,ξ,p0,center⟩ := Center.point p nu ψ base.open_sub F.atlas.localRing
    base.le_local F.atlas.local_le int
  rw [← map_one M.stable_open.action,M.compare_open i,map_one]
  apply M.inertia i (sur i) (ψ.comp (Subring.inclusion (F.atlas.local_le i))) u ξ p0
    center (h.nonzero base M.tame ψ i) (free i E p0)
  exact fun x => fix (Subring.inclusion (F.atlas.local_le i) x)

end Symmetries

/-- The algebraic lift with its action over the open where every weight is a unit. -/
structure OpenLift (m : ℕ) (ρ : G →* RingAut R) (D S : Subring R) : Prop where
  stable : Stable ρ S
  finite : Finite stable.action.range
  fixed : S ⊓ invariants ρ = D
  integral : ∀ x ∈ S, IsIntegral D x
  free : FreeOn stable m

end CatLib.Frobenius.External.Companion.Specialization
