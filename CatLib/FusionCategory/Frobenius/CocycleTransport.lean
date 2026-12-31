/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:44:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniversalExtension
public import CatLib.FusionCategory.Frobenius.SeparatedWeights

/-! # Frobenius on continuous cocycles and its two spectral parts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000


namespace Family
open Spectrum adicCocycles
variable {G : Type} [Group G] [TopologicalSpace G]
    {V H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ G V} {U : End ℂ V} {A : End ℂ H}
    {σ : G →ₜ* G}

variable (L : (End ℂ V)ˣ) (σ)
    (t : ∀ g, L.val * ρ g = ρ (σ g) * L.val)

omit [TopologicalSpace G] in
theorem inverse_eq {G' : Type} [Group G'] {ρ' : Representation ℂ G' V}
    {s : G' → G'} (h : ∀ g, L.val * ρ' g = ρ' (s g) * L.val) (g : G') :
    L.inv * ρ' (s g) = ρ' g * L.inv := by
  apply L.mul_right_inj.mp
  rw [← mul_assoc,L.val_inv,one_mul,← mul_assoc,h,mul_assoc,L.val_inv,mul_one]

def rewind (t : ∀ g, L.val * ρ g = ρ (σ g) * L.val) : End ℂ (adicCocycles κ.toRingHom ρ) where
  toFun z := ⟨⟨fun g => L.inv (adicCocycles.eval (σ g) z),
    (groupCohomology.mem_cocycles₁_iff _).mpr (by
      intro g h
      change L.inv (adicCocycles.eval (σ (g*h)) z) = ρ g (L.inv _) + L.inv _
      rw [map_mul,adicCocycles.law,map_add,← End.mul_apply,
        inverse_eq L (s := σ) t,End.mul_apply])⟩,
    ((adicCocycles.continuous z).comp σ.continuous).map L.inv⟩
  map_add' z w := adicCocycles.ext fun g => by
    change L.inv (adicCocycles.eval (σ g) (z+w)) = L.inv (adicCocycles.eval (σ g) z) + L.inv (adicCocycles.eval (σ g) w)
    rw [map_add,map_add]
  map_smul' a z := adicCocycles.ext fun g => by
    change L.inv (adicCocycles.eval (σ g) (a • z)) = a • L.inv (adicCocycles.eval (σ g) z)
    rw [map_smul,map_smul]

variable {L σ}

theorem back_injective (onto : Surjective σ) :
    Injective (rewind (κ := κ) σ L t) := by
  intro z w e
  apply adicCocycles.ext
  intro g
  obtain ⟨g,rfl⟩ := onto g
  exact ((End.isUnit_iff _).mp L⁻¹.isUnit).1 (congrArg (adicCocycles.eval g) e)

variable [FiniteDimensional ℂ H]

theorem on_space (E : H ≃ₗ[ℂ] adicCocycles κ.toRingHom ρ) (u : IsUnit U)
    (a : ∀ g, U * ρ g = ρ (σ g) * U) (onto : Surjective σ) :
    ∃ P : End ℂ H, IsUnit P ∧ Equivariant E.toLinearMap σ U P := by
  obtain ⟨R,rfl⟩ := u
  let S : End ℂ H := (E.symm.toLinearMap.comp (rewind σ R a)).comp E.toLinearMap
  have i : Injective S :=
    E.symm.injective.comp ((back_injective (κ := κ) a onto).comp E.injective)
  obtain ⟨Q,e⟩ := (End.isUnit_iff S).mpr ⟨i,LinearMap.surjective_of_injective i⟩
  refine ⟨Q.inv,Q⁻¹.isUnit,?_⟩
  intro g z
  have b : E.symm (rewind σ R a (E (Q.inv z))) = z := by
    change S (Q.inv z) = z
    rw [← e,← End.mul_apply,Q.val_inv,End.one_apply]
  rw [LinearEquiv.symm_apply_eq] at b
  have h := congrArg (adicCocycles.eval g) b
  change R.inv (adicCocycles.eval (σ g) (E (Q.inv z))) = adicCocycles.eval g (E z) at h
  change R.val (adicCocycles.eval g (E z)) = adicCocycles.eval (σ g) (E (Q.inv z))
  rw [← h,← End.mul_apply,R.val_inv,End.one_apply]

variable {B : H →ₗ[ℂ] adicCocycles κ.toRingHom ρ}

theorem Equivariant.inside (a : Equivariant B σ U A) :
    Equivariant (B.comp (Spectrum.inside A).subtype) σ U (inner A) :=
  fun g h => a g h.val

theorem Equivariant.outside (a : Equivariant B σ U A) :
    Equivariant (B.comp (Spectrum.outside A).subtype) σ U (outer A) :=
  fun g h => a g h.val

end Family

end CatLib.Frobenius.Growth
