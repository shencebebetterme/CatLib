/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:43:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WildResidues

/-! # Transport of strict bounds

For comparing rigidity, it suffices to descend individual eigenvectors.
This form works when the geometric group of a field has cohomology
of infinite dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {A B Q U V W K L : Type} [Group A] [TopologicalSpace A]
  [Group B] [TopologicalSpace B] [Group Q] [TopologicalSpace Q]
  [Group U] [TopologicalSpace U] [AddCommGroup V] [Module ℂ V] [NormedField K]
  [AddCommGroup W] [Module ℂ W] [NormedField L] {κ : ℂ →+* K} {ι : ℂ →+* L}
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q]
  {a : A} {R : ℝ}

namespace FrobeniusMap
variable (F : FrobeniusMap j k s t)

theorem below_of_image (c : PlaceContinuous κ ρ) (a : A)
    (h : F.target.Below c (t a) R)
    (all : ∀ {l : ℂ} {x : adicH1 κ (pull (pull ρ t) j)},
      End.HasEigenvector ((F.source.coefficients (pull ρ t)).h1 (κ := κ)
        ((F.cont c).comp F.source.continuous) a) l x → R ≤ ‖l‖ →
        x ∈ range ((F.restriction ρ).first κ)) :
    F.source.Below (F.cont c) a R := by
  intro l x e
  by_contra! large
  obtain ⟨y,rfl⟩ := all e large
  apply large.not_gt
  apply h (x := y)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,fun m => e.2 (by rw [m,map_zero])⟩
  apply F.injective ρ κ
  have eq := (F.restriction ρ).natural (κ := κ)
    ((F.cont c).comp F.source.continuous) (c.comp F.target.continuous)
    (F.source.coefficients (pull ρ t)) (F.target.coefficients ρ) a (t a) (fun _ => rfl)
    (fun b => by rw [NormalInclusion.coefficients_act,F.action,map_inv]; rfl) y
  rw [← eq,End.mem_eigenspace_iff.mp e.1,map_smul]

end FrobeniusMap

omit [TopologicalSpace U] [T2Space U] [IsTopologicalGroup U] in
theorem matching_inverse [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {τ : Representation ℂ U W} {x : U} (h : (ρ x).charpoly = (τ x).charpoly) :
    (ρ x⁻¹).charpoly = (τ x⁻¹).charpoly := by
  have hd : finrank ℂ W = finrank ℂ V := by
    rw [← LinearMap.charpoly_natDegree (τ x),← h,LinearMap.charpoly_natDegree]
  let e := LinearEquiv.ofFinrankEq W V hd
  let σ : Representation ℂ U V := e.conjRingEquiv.toMonoidHom.comp τ
  have he (y : U) : (σ y).charpoly = (τ y).charpoly := e.charpoly_conj (τ y)
  exact (inverse_of_charpoly (ρ := ρ) (τ := σ) (h.trans (he x).symm)).trans (he _)

namespace NormalInclusion

/-- Transfer of a strict spectral bound, with tests given by geometric
Frobenius. Only the adjoint systems will be needed. -/
def ComparesBounds (N : NormalInclusion j) (κ : ℂ →+* K) (ι : ℂ →+* L)
    (X : Set A) (a : A) (R : ℝ) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
    (c : PlaceContinuous κ ρ) (d : PlaceContinuous ι τ),
    InvariantProjections ρ → InvariantProjections τ →
    (∀ x ∈ X, PureAt ρ x) → (∀ x ∈ X, PureAt τ x) →
    (∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly) →
    N.Below c a R → N.Below d a R

end NormalInclusion

end CatLib.Frobenius.External.Companion
