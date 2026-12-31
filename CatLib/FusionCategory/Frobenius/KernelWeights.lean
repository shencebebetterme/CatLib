/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:19:10 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.CocycleTime

/-! # Expanding samples on the kernel of a fixed representation

A common positive iterate works for all continuous cocycles and all
kernel elements. Their partial sums differ from positive modes by a
constant. No eigenbasis or semisimplicity of the pullback is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Spectrum Pencil Family
variable {r n ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V H : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    {ρ : Representation ℂ (GroupOf r n) V} {D : Chart Growth.first (GroupOf r n)}
    {f : FreePair} {σ : GroupOf r n →ₜ* GroupOf r n}
    {B : H →ₗ[ℂ] adicCocycles κ.toRingHom ρ} {A : End ℂ H}


def PrimitiveSteps (u : Samples) :=
  ∀ w : Samples, w 0 = 0 → (∀ j, w (j+1)-w j = u j) →
    ∃ v ∈ positive κ, ∀ j, w j = v j - v 0

def KernelWeights (κ : ℂ ≃+* PadicAlgCl ℓ) (ρ : Representation ℂ (GroupOf r n) V)
    (σ : GroupOf r n →ₜ* GroupOf r n) (k : ℕ) :=
  ∀ (z : adicCocycles κ.toRingHom ρ) (l : Dual ℂ V) (g), ρ g = 1 →
    let u := fun j => l (adicCocycles.eval (σ^[k*j] g) z)
    u ∈ positive κ ∧ PrimitiveSteps (κ := κ) u

theorem rewind_fix {G : Type*} {σ : G → G} {A : Type*} {ρ : G → A}
    (e : ∀ g, ρ (σ g) = ρ g) (m : ℕ) (g : G) : ρ (σ^[m] g) = ρ g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',e,ih]

theorem kernel_equiv (t : Testing κ p r n D f σ) (hr : 0 < r) (q : D.GoodPrime p)
    (ne : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ)
    (fix : ∀ g, ρ (σ g) = ρ g) (E : H ≃ₗ[ℂ] adicCocycles κ.toRingHom ρ) :
    ∃ k : ℕ, 0 < k ∧ KernelWeights κ ρ σ k := by
  obtain ⟨M,m⟩ := t.present hr q ne c av identity_pure (fun g => by rw [one_mul,mul_one,fix])
    E
  let B := E.toLinearMap.comp (Spectrum.outside M).subtype
  obtain ⟨T,k,hk,b,e⟩ := forward (B := B) t q ne c av fix m (E.injective.comp (Submodule.subtype_injective _))
  refine ⟨k,hk,?_⟩
  intro z l g hg
  obtain ⟨x,v,h⟩ := m.covers z
  have a (j : ℕ) : adicCocycles.eval (σ^[k*j] g) z = Family.value B g ((T^j) x) := by
    have d := h (σ^[k*j] g)
    rw [rewind_fix fix,hg,End.one_apply] at d
    exact (add_left_cancel d).trans (e _ _ x)
  dsimp only
  simp_rw [a]
  exact ⟨positive_coefficients b (l.comp (Family.value B g)) x,
    fun _ h₀ s => positive_steps (l.comp (Family.value B g)) x b h₀ s⟩

theorem kernel_weights (t : Testing κ p r n D f σ) (hr : 0 < r) (q : D.GoodPrime p)
    (ne : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ)
    (fix : ∀ g, ρ (σ g) = ρ g) :
    ∃ k : ℕ, 0 < k ∧ KernelWeights κ ρ σ k := by
  have := space_finite (κ := κ) (ρ := ρ)
  exact kernel_equiv (H := ↥(adicCocycles κ.toRingHom ρ)) t hr q ne c av fix
    (LinearEquiv.refl ℂ _)
end CatLib.Frobenius.Growth.Torus
