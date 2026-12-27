/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:37:30 +08:00
-/
module

public import CatLib.LinearAlgebra.CongruenceTorsion
public import Mathlib.RepresentationTheory.Basic

/-! # Kernels of generic and specialized representations
-/

@[expose] public section
noncomputable section
namespace Representation
variable {R K M N G : Type*} [CommRing R] [CommRing K] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module K N] [Group G]
  {ρ : Representation R G M} {σ : Representation K G N}
  {π : M →+ N} {g : G}

/-- A change of scalars cannot make a generically trivial action nontrivial
when the images of the generic vectors span. -/
theorem eq_one_of_span (hπ : Submodule.span K (Set.range π) = ⊤)
    (he : ∀ x, π (ρ g x) = σ g (π x)) (hg : ρ g = 1) : σ g = 1 := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span K (Set.range π) := by rw [hπ]; trivial
  change σ g x = x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩ := hy
    rw [← he, hg]; rfl
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | smul _ _ _ ha => rw [map_smul, ha]

/-- A finite-order action in the kernel at a classical parameter lifts to
the generic kernel. Linear functionals must separate generic vectors. -/
theorem eq_one_of_congruence [IsNoetherianRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊤) (hπ : ∀ x, π x = 0 → x ∈ (I • ⊤ : Submodule R M))
    (he : ∀ x, π (ρ g x) = σ g (π x)) (hg : σ g = 1)
    {m : ℕ} (hf : ρ g ^ m = 1) (hm : IsUnit (m : R))
    (sep : ∀ x : M, x ≠ 0 → ∃ p : M →ₗ[R] R, p x ≠ 0) : ρ g = 1 := by
  refine Module.End.eq_one_of_finite_order_congruent hI hf hm (fun x => hπ _ ?_) sep
  rw [map_sub, he, hg]; exact sub_self _

end Representation
