/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:48:10 +08:00
-/
module

public import CatLib.RepresentationTheory.OrbitLattice
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Filtration
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-! # Kernels in a tower of reductions

Krull intersection separates distinct operators on a finite torsion-free
module. If the representation has finite image, the original kernel is
already attained at every sufficiently deep stage.
-/

public section
namespace MonoidHom
open Submodule Filter

variable {G M R : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : G →* (M ≃ₗ[R] M))

theorem factor_modIdeal {I J : Ideal R} (h : I ≤ J) (g : G)
    (x : M ⧸ I • (⊤ : Submodule R M)) :
    factor (smul_mono_left h) (ρ.modIdeal I g x) =
      ρ.modIdeal J g (factor (smul_mono_left h) x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem mem_ker_modIdeal {I : Ideal R} {g : G} :
    g ∈ (ρ.modIdeal I).ker ↔ ∀ x, ρ g x - x ∈ I • (⊤ : Submodule R M) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x
    exact (Submodule.Quotient.eq _).mp (LinearEquiv.congr_fun h (Submodule.Quotient.mk x))
  · intro h
    apply LinearEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.eq _).mpr (h x)

theorem ker_modIdeal_mono {I J : Ideal R} (h : I ≤ J) :
    (ρ.modIdeal I).ker ≤ (ρ.modIdeal J).ker :=
  fun _ hg => ρ.mem_ker_modIdeal.mpr fun x => smul_mono_left h (ρ.mem_ker_modIdeal.mp hg x)

variable [IsDomain R] [IsNoetherianRing R] [Module.IsTorsionFree R M] [Module.Finite R M]
    {I : Ideal R}

theorem iInf_ker_modIdeal_pow (hi : I ≠ ⊤) :
    (⨅ n : ℕ, (ρ.modIdeal (I ^ n)).ker) = ρ.ker := by
  ext g
  rw [Subgroup.mem_iInf, MonoidHom.mem_ker]
  simp only [mem_ker_modIdeal]
  rw [forall_comm]
  simp_rw [← Submodule.mem_iInf, I.iInf_pow_smul_eq_bot_of_isTorsionFree hi, Submodule.mem_bot, sub_eq_zero]
  exact ⟨fun h => LinearEquiv.ext h,fun h x => LinearEquiv.congr_fun h x⟩

theorem eventually_ker_modIdeal_pow [Finite ρ.range] (hi : I ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, (ρ.modIdeal (I ^ n)).ker = ρ.ker := by
  let σ := ρ.range.subtype
  have key : ∀ᶠ n : ℕ in atTop, ∀ g : ρ.range,
      g ∈ (σ.modIdeal (I ^ n)).ker ↔ g ∈ σ.ker := by
    rw [eventually_all]
    intro g
    by_cases hg : g ∈ σ.ker
    · have ht := hg
      rw [← σ.iInf_ker_modIdeal_pow hi, Subgroup.mem_iInf] at ht
      exact Eventually.of_forall fun n => iff_of_true (ht n) hg
    · have ht := hg
      rw [← σ.iInf_ker_modIdeal_pow hi, Subgroup.mem_iInf, not_forall] at ht
      obtain ⟨m,hm⟩ := ht
      exact (eventually_ge_atTop m).mono fun _ hn =>
        iff_of_false (fun hx => hm (σ.ker_modIdeal_mono (Ideal.pow_le_pow_right hn) hx)) hg
  refine key.mono fun n hn => ?_
  ext g
  have h := hn (ρ.rangeRestrict g)
  rw [mem_ker_modIdeal, MonoidHom.mem_ker] at h ⊢
  exact h

section
variable {K V : Type*} [Field K] [Algebra R K] [AddCommGroup V]
    [Module K V] [Module R V] [IsScalarTower R K V] (τ : G →* (V ≃ₗ[K] V))
    {L : Submodule R V} [hL : IsLattice K L] (hs : ∀ g, τ g '' (L : Set V) = L)

omit [IsDomain R] [IsNoetherianRing R] in
theorem ker_onLattice : (τ.onLattice hs).ker = τ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    have he : (τ g).toLinearMap = LinearMap.id := by
      apply LinearMap.ext_on hL.span_eq_top
      intro x hx
      exact congrArg Subtype.val (LinearEquiv.congr_fun h ⟨x,hx⟩)
    exact LinearEquiv.ext fun x => LinearMap.congr_fun he x
  · intro h
    exact LinearEquiv.ext fun x => Subtype.ext (LinearEquiv.congr_fun h x.val)

theorem eventually_ker_onLattice [Finite G] [Module.IsTorsionFree R V] (hi : I ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, ((τ.onLattice hs).modIdeal (I ^ n)).ker = τ.ker := by
  have : Finite (τ.onLattice hs).range :=
    Finite.of_surjective _ (τ.onLattice hs).rangeRestrict_surjective
  simpa only [ker_onLattice] using (τ.onLattice hs).eventually_ker_modIdeal_pow hi

end
end MonoidHom
