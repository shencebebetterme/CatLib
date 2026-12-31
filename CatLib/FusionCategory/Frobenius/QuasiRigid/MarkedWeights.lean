/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:24:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedResidues
public import CatLib.FusionCategory.Frobenius.CoverDuality

/-! # Lower weight bound for a parabolic eigenclass
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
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

theorem marked_lower {S : Set B} (c : PlaceContinuous κ.toRingHom ρ) (hq : 0 < q)
    (h : MarkedResidues ℓ S D t)
    (triv : β t = 1 ∧ eval t z = 0)
    (off : ∀ g ∈ S, β g = 1) (loc : ∀ g ∈ D, ExactAt z g)
    (small : ∀ g, nearOne (matrixPlace V κ (β g)))
    (ext : ∀ g, nearOne (matrixPlace (V × ℂ) κ (E g)))
    (st : ∀ g ∈ D, N.action a g ∈ D)
    (scale : ∀ y ∈ localCocycles κ.toRingHom E D, eval (N.action a t) y = (q : ℂ) • eval t y)
    (upper : ∀ u, ∀ x ∈ vanishingClasses κ.toRingHom β S,
      End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
        (c.comp N.continuous) a) u x → (q : ℝ) * ‖u‖ ^ 2 ≤ 1)
    (hz : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom β z)) :
    middleRadius q ≤ ‖l‖ := by
  have b : PlaceContinuous κ.toRingHom β := c.comp N.continuous
  have := h.finite b off small
  have k (g) (m : g ∈ S) : E g = 1 :=
    (P.pullForm j).extension_trivial z (off g m) ((loc _ (h.sub m)).zero (off g m))
  have sp := h.span ((P.pullForm j).continuous_extension z b) k ext
  obtain ⟨v,mv,ev⟩ := N.reciprocal_local P z h.sub off c
    ((P.pullForm j).extension_trivial z triv.1 triv.2) loc st scale (h.scalar κ) sp hz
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
