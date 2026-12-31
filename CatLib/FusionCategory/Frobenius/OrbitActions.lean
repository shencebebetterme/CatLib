/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:23:16 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.FiniteDiagonalValues

/-! # Continuing an entire orbit of representations

The group law is an identity of regular functions because it holds
at every arithmetic sample. No presentation is needed to specialize it.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
   {b : Basis I ℂ V} {τ : Representation ℂ G V}


theorem Varies.equal {f g : Point κ → V} (h : Varies f) (t : Varies g)
    (e : ∀ j, f (atTime κ j) = g (atTime κ j)) (φ : Point κ) : f φ = g φ := by
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨a,p⟩ := (h.sub t) l
  dsimp only at p
  have z : a = 0 := by
    apply orbit_injective κ
    rw [map_zero]
    ext1 j
    change atTime κ j a = 0
    rw [← p,e,sub_self,map_zero]
  rw [p,z,map_zero]

theorem action_of_samples [FiniteDimensional ℂ V] {M : Point κ → G → End ℂ V}
    (h : ∀ g v, Varies (fun φ => M φ g v))
    {R : ℕ → Representation ℂ G V} (e : ∀ j g, M (atTime κ j) g = R j g) :
    ∃ ρ : Point κ → Representation ℂ G V, ∀ φ g, ρ φ g = M φ g := by
  refine ⟨fun φ => {toFun := M φ, map_one' := ?_, map_mul' := ?_},fun _ _ => rfl⟩
  · apply LinearMap.ext
    intro v
    exact (h 1 v).equal (Varies.const v) (fun j => by rw [e,map_one,End.one_apply]) φ
  · intro g a
    apply LinearMap.ext
    intro v
    exact (h (g*a) v).equal (Varies.linear (f := fun φ => M φ g) (h g) (h a v))
      (fun j => by rw [e,e,e,map_mul,End.mul_apply]) φ

theorem varies_on_basis [Fintype I] (b : Basis I ℂ V) {M : Point κ → End ℂ V}
    (h : ∀ i, Varies (fun φ => M φ (b i))) (x : V) :
    Varies (fun φ => M φ x) := by
  rw [← b.sum_repr x]
  simp_rw [map_sum,map_smul]
  exact Varies.sum _ fun i _ => (Varies.const _).smul (h i)

theorem interpolate [Finite I] [FiniteDimensional ℂ V]
    (b : Basis I ℂ V) (R : ℕ → Representation ℂ G V)
    (h : ∀ g i, ∃ u : Samples, Phase κ u ∧ ∀ j, R j g (b i) = u j • R 0 g (b i)) :
    ∃ ρ : Point κ → Representation ℂ G V,
      VariesAction ρ ∧ ∀ j, ρ (atTime κ j) = R j := by
  let := Fintype.ofFinite I
  choose u p e using h
  choose a t using fun g i => phase_point (p g i)
  let M (φ : Point κ) (g : G) : End ℂ V := b.constr ℂ (fun i => φ (a g i) • R 0 g (b i))
  have m (φ g i) : M φ g (b i) = φ (a g i) • R 0 g (b i) := b.constr_basis ℂ _ _
  have z (g v) : Varies (fun φ => M φ g v) := by
    apply varies_on_basis b
    intro i
    simp_rw [m]
    exact (Varies.scalar _).smul (Varies.const _)
  have l (j g) : M (atTime κ j) g = R j g := by
    apply b.ext
    intro i
    rw [m,t,e g i j]
  obtain ⟨ρ,hρ⟩ := action_of_samples (M := M) z l
  refine ⟨ρ,fun g v => ?_,fun j => MonoidHom.ext fun g => ?_⟩
  · simp_rw [hρ]
    exact z g v
  rw [hρ,l]

theorem VariesAction.torsion [Finite I] [Finite F] [Group.FG G]
    {ρ : Point κ → Representation ℂ G V} (h : VariesAction ρ) (q : G →* F)
    (b : Basis I ℂ V)
    (m : ∀ g, q g = 1 → ∀ i, ∃ u : Samples, Expanding κ u ∧
      ∀ j, ρ (atTime κ j) g (b i) = u j • b i)
    (χ : Character κ) : (range (ρ (atRoots κ χ))).Finite := by
  apply finite_lift (b := b) q
  intro g hg i
  obtain ⟨u,p,l⟩ := m g hg i
  obtain ⟨a,t,r⟩ := expanding_point p
  exact ⟨_,r χ,(h g (b i)).equal ((Varies.scalar a).smul (Varies.const (b i)))
    (fun j => by rw [t,l j]) _⟩

end CatLib.Frobenius.Growth.Torus
