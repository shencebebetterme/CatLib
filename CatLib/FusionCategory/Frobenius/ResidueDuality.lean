/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:57:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidueSpectrum
public import CatLib.FusionCategory.Frobenius.ResidueQuotient
public import CatLib.FusionCategory.Frobenius.ParabolicWeights

/-! # A lower weight bound from a single puncture

Use a finite cover where both the coefficients and the extension
reduce to the identity. The ordinary upper bound is needed only for
classes unramified away from the selected puncture.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000

variable {A B V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [T2Space B] [IsTopologicalGroup B]
  [TotallyDisconnectedSpace B] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A V}
  {j : B →* A} {D : Set B} {t : B} {q : ℕ} {l : ℂ} {a : A}

namespace NormalInclusion

variable (N : NormalInclusion j) (P : InvariantForm ρ)
  (z : adicCocycles κ.toRingHom (pull ρ j))

local notation "β" => pull ρ j
local notation "E" => InvariantForm.extension (κ := κ.toRingHom) (InvariantForm.pullForm P j) z

theorem residue_lower (c : PlaceContinuous κ.toRingHom ρ) (hq : 0 < q)
    (h : FiniteResidues ℓ D t)
    (triv : ∀ g ∈ insert t D, β g = 1 ∧ eval g z = 0)
    (small : ∀ g, nearOne (matrixPlace V κ (β g)))
    (ext : ∀ g, nearOne (matrixPlace (V × ℂ) κ (E g)))
    (st : ∀ g ∈ D, N.action a g ∈ D)
    (scale : ∀ y ∈ vanishing κ.toRingHom E D, eval (N.action a t) y = (q : ℂ) • eval t y)
    (upper : ∀ u, ∀ x ∈ vanishingClasses κ.toRingHom β D,
      End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
        (c.comp N.continuous) a) u x → (q : ℝ) * ‖u‖ ^ 2 ≤ 1)
    (hz : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom β z)) :
    middleRadius q ≤ ‖l‖ := by
  obtain ⟨n,x,f⟩ := h.free
  have b : PlaceContinuous κ.toRingHom β := c.comp N.continuous
  have k : ∀ g ∈ D ∪ otherPrimes B ℓ, β g = 1 :=
    fun g m => m.elim (fun e => (triv g (.inr e)).1) (kills_other_primes b small g)
  have := f.finite_classes k κ
  have et (g) (m : g ∈ insert t D) : E g = 1 :=
    (P.pullForm j).extension_trivial z (triv g m).1 (triv g m).2
  have sp := f.residue_span h.relation h.cover ((P.pullForm j).continuous_extension z b)
    (fun g m => et g (.inr m)) ext
  obtain ⟨v,mv,ev⟩ := N.reciprocal_of_residue P z c et st scale (h.relation.scalar κ) sp hz
  let F := (N.coefficients ρ).h1 (κ := κ.toRingHom) b
  have k₁ := End.mem_eigenspace_iff.mp ev.1
  have eq : v = ((q : ℂ) * l) • F a v := by
    have m := congrArg (F a) k₁
    change F a (F a⁻¹ v) = F a (((q : ℂ) * l) • v) at m
    rwa [F.self_inv_apply,map_smul] at m
  have ne : (q : ℂ) * l ≠ 0 := fun he => ev.2 (by rwa [he,zero_smul] at eq)
  have fe : End.HasEigenvector (F a) ((q : ℂ) * l)⁻¹ v := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_,ev.2⟩
    conv_rhs => rw [eq,inv_smul_smul₀ ne]
  exact middleRadius_lower hq (norm_reciprocal (mul_inv_cancel₀ ne) (upper _ v mv fe))

end NormalInclusion

end CatLib.Frobenius.External.Companion
