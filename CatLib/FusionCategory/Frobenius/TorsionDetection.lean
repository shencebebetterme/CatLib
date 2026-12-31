/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:12:57 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitCocycles

/-! # Boundary detection from torsion fibers

The open set is chosen after imposing all cocycle identities. The
local test sets may be infinite. Only their index set must be finite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
open groupCohomology
variable {G V J : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {R : Point κ → Representation ℂ G V} {S : Set G}


def principalMap (R : Point κ → Representation ℂ G V) (φ : Point κ) (g : G) :
    V →ₗ[ℂ] V := R φ g - LinearMap.id

omit [FiniteDimensional ℂ V] in
theorem Reader.detects (r : Reader R S) (A : J → Set G) (φ : Point κ) :
    Detection A (R φ) ↔ Extends (r.equations A φ) (r.value φ) (principalMap R φ) := by
  constructor
  · intro t x m
    obtain ⟨a,b⟩ := (r.equations_iff A φ x).mp m
    let z : cocycles₁ (Rep.of (R φ)) := ⟨fun g => r.read φ g x.1,(mem_cocycles₁_iff _).mpr a⟩
    obtain ⟨v,e⟩ := (H1π_eq_zero_iff z).mp
      (t z fun j => ⟨x.2 j,fun g hg => (b j g hg).symm⟩)
    exact ⟨v,fun g => (congrFun e g).symm⟩
  · intro t z a
    choose v hv using a
    let x : Unknown S J V := (restrict (V := V) z S,v)
    have m : ∀ i, r.equations A φ i x = 0 := by
      rw [r.equations_iff]
      dsimp only [x]
      simp_rw [r.eval]
      exact ⟨(mem_cocycles₁_iff _).mp z.2,fun j g hg => (hv j g hg).symm⟩
    obtain ⟨w,e⟩ := t x m
    apply (H1π_eq_zero_iff z).mpr
    refine ⟨w,funext fun g => ?_⟩
    exact (e g).symm.trans (r.eval φ g z)

theorem detection_transfer [Group.FG G] [Finite J] (h : VariesAction R) (A : J → Set G) :
    ∃ m χ, Detection A (R (atTime κ m)) ↔ Detection A (R (atRoots κ χ)) := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  obtain ⟨r⟩ := exists_reader h gen
  obtain ⟨m,χ,e⟩ := transfer (r.equations A) (r.value (J := J)) (principalMap R)
    (r.varies_system A h) (fun g x => r.varies g x.1) (fun g x => (h g x).sub (Varies.const x))
  exact ⟨m,χ,by rw [r.detects,r.detects]; exact e⟩

open Association Disk.Cuts Sphere Boundary External Hodge TwistQuotient
variable {n r : ℕ}

abbrev Fan (n : ℕ) := {p : Fin n × Fin n //
  0 < p.1.val ∧ p.1.val < p.2.val ∧ p.2.val + 1 < n}

def intervals (r : ℕ) (p : Fan n) : Set (Ordered r n) :=
  {meridian r n 0 p.val.2.val,meridian r n p.val.1.val (p.val.2.val+1)}

omit [FiniteDimensional ℂ V] in
theorem fan_iff (τ : Representation ℂ (Ordered r n) V) :
    FanDetection τ ↔ Detection (intervals (n := n) r) τ := by
  constructor
  · intro t b e
    apply t b
    intro i j hi ij jn
    let p : Fan n := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),hi,ij,jn⟩
    obtain ⟨v,h⟩ := e p
    exact ⟨v,h _ (Set.mem_insert _ _),h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  · intro t b e
    apply t b
    rintro ⟨⟨i,j⟩,hi,ij,jn⟩
    obtain ⟨v,a,b⟩ := e i j hi ij jn
    refine ⟨v,?_⟩
    rintro _ (rfl|rfl)
    · exact a
    · exact b

open External.Companion External.Companion.Weights
theorem torsion_fan (a : WeightedOrdered r n) (hr : 0 < r)
    {R : Point κ → Representation ℂ (Ordered r n) V} (h : VariesAction R)
    (t : ∀ χ, (Set.range (R (atRoots κ χ))).Finite) :
    ∃ m, FanDetection (R (atTime κ m)) := by
  have := ordered_fg r n
  obtain ⟨m,χ,e⟩ := detection_transfer h (intervals r)
  exact ⟨m,(fan_iff _).mpr (e.mpr ((fan_iff _).mp (finite_fan a hr (t χ))))⟩

end CatLib.Frobenius.Growth.Torus
