/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:12:15 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitLinearProjection
public import CatLib.FusionCategory.Frobenius.OrderedFanDetection

/-! # Reading a cocycle from values on finitely many generators

No finite presentation is required. We impose the cocycle identity
for every product and use a separate local primitive on each test set.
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

def VariesAction (R : Point κ → Representation ℂ G V) :=
  ∀ g x, Varies (fun φ => R φ g x)

abbrev restrict (b : G → V) (S : Set G) := fun s : S => b s

structure Reader (R : Point κ → Representation ℂ G V) (S : Set G) where
  read : Point κ → G → (S → V) →ₗ[ℂ] V
  varies : ∀ g x, Varies (fun φ => read φ g x)
  eval : ∀ φ g (b : cocycles₁ (Rep.of (R φ))), read φ g (restrict (V := V) b S) = b g

theorem exists_reader (h : VariesAction R) (gen : Submonoid.closure S = ⊤) :
    Nonempty (Reader R S) := by
  have e (g) : ∃ f : Point κ → (S → V) →ₗ[ℂ] V, (∀ x, Varies (fun φ => f φ x)) ∧
      ∀ φ (b : cocycles₁ (Rep.of (R φ))), f φ (restrict (V := V) b S) = b g := by
    have hg : g ∈ Submonoid.closure S := by rw [gen]; trivial
    induction hg using Submonoid.closure_induction with
    | mem g hg => exact ⟨fun _ => LinearMap.proj ⟨g,hg⟩,fun _ => Varies.const _,fun _ _ => rfl⟩
    | one =>
      refine ⟨fun _ => 0,fun _ => Varies.const _,fun φ b => ?_⟩
      exact (cocycles₁_map_one b).symm
    | mul g a _ _ p q =>
      obtain ⟨f,m,t⟩ := p
      obtain ⟨k,l,u⟩ := q
      refine ⟨fun φ => (R φ g).comp (k φ) + f φ,
        fun x => (Varies.linear (f := fun φ => R φ g) (h g) (l x)).add (m x),fun φ b => ?_⟩
      rw [LinearMap.add_apply,LinearMap.comp_apply,t,u]
      exact ((mem_cocycles₁_iff _).mp b.2 g a).symm
  choose f k t using e
  exact ⟨fun φ g => f g φ,k,fun φ g => t g φ⟩

def Detection (A : J → Set G) (ρ : Representation ℂ G V) : Prop :=
  ∀ b : cocycles₁ (Rep.of ρ),
    (∀ j, ∃ v, ∀ g ∈ A j, ρ g v - v = b g) → H1π _ b = 0

abbrev Unknown (S : Set G) (J V : Type) := (S → V) × (J → V)
abbrev Rows (A : J → Set G) := (G × G) ⊕ (Σ j, A j)

namespace Reader
variable (r : Reader R S) (A : J → Set G)

def value (φ : Point κ) (g : G) : Unknown S J V →ₗ[ℂ] V :=
  (r.read φ g).comp (LinearMap.fst _ _ _)

def equations (φ : Point κ) : Rows A → Unknown S J V →ₗ[ℂ] V :=
  Sum.elim
    (fun u => r.value φ (u.1*u.2) - ((R φ u.1).comp (r.value φ u.2) + r.value φ u.1))
    (fun jp =>
      let e := (LinearMap.proj jp.1).comp (LinearMap.snd ℂ (S → V) (J → V))
      r.value φ jp.2 - ((R φ jp.2).comp e - e))

theorem varies_system (h : VariesAction R) (i : Rows A) (x : Unknown S J V) :
    Varies (fun φ => r.equations A φ i x) := by
  rcases i with ⟨g,l⟩|⟨j,g⟩
  · exact (r.varies (g*l) x.1).sub
      ((Varies.linear (f := fun φ => R φ g) (h g) (r.varies l x.1)).add (r.varies g x.1))
  · exact (r.varies g x.1).sub ((h g (x.2 j)).sub (Varies.const _))

omit [FiniteDimensional ℂ V] in
theorem equations_iff (φ : Point κ) (x : Unknown S J V) :
    (∀ i, r.equations A φ i x = 0) ↔
    (∀ g l, r.read φ (g*l) x.1 = R φ g (r.read φ l x.1) + r.read φ g x.1) ∧
    ∀ j g, g ∈ A j → r.read φ g x.1 = R φ g (x.2 j) - x.2 j := by
  constructor
  · intro e
    exact ⟨fun g l => sub_eq_zero.mp (e (.inl (g,l))),
      fun j g t => sub_eq_zero.mp (e (.inr ⟨j,g,t⟩))⟩
  · rintro ⟨p,q⟩ (⟨g,l⟩|⟨j,g,t⟩)
    · exact sub_eq_zero.mpr (p g l)
    · exact sub_eq_zero.mpr (q j g t)

end Reader

end CatLib.Frobenius.Growth.Torus
