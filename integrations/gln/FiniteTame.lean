/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:19:05 +08:00
-/
import integrations.gln.InertiaTransfer

/-! # Bounded ramification of Galois companions

For a single system the function-field theorem compares the unramified
places. The invariant-space argument upgrades this to a relation on
every inertia group in the finite-monodromy case.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots FormalCombinationPowerSums
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open External.Companion Module FrobeniusOnCocyclesPart06

variable {ka K V F : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l m : ℕ} [Fact l.Prime] [Fact m.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group F] [Finite F]
  {S : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l} {ι : ℂ ≃+* PadicAlgCl m}
  {ρ τ : Representation ℂ (GK K) V} {f : GK K →* F}

theorem LocalFactors.transfer (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (κ : ℂ ≃+* PadicAlgCl l) (ι : ℂ ≃+* PadicAlgCl m)
    (σ : Gal K l (finrank ℂ V)) (π : Gal K m (finrank ℂ V))
    (a : FiniteTame S σ.ρ)
    (un : ∀ v : P ka K, π.Unr v ↔ σ.Unr v)
    (roots : ∀ v : P ka K, σ.Unr v → ∃ U, σ.HasFrobeniusRootsAt v U ∧
      π.HasFrobeniusRootsAt v (U.map (κ.symm.trans ι)) ∧
      ∀ z ∈ U, ∀ io : PadicAlgCl l →+* ℂ, ‖io z‖ = 1) :
    FiniteTame S π.ρ := by
  obtain ⟨α,c,x⟩ := representation_of_matrices (V := V) κ σ.ρ σ.cont
  obtain ⟨β,d,y⟩ := representation_of_matrices (V := V) ι π.ρ π.cont
  have c₁ (g) : α g = 1 ↔ σ.ρ g = 1 := by
    rw [← (matrixPlace V κ).injective.eq_iff,x,map_one]
    exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩
  have d₁ (g) : β g = 1 ↔ π.ρ g = 1 := by
    rw [← (matrixPlace V ι).injective.eq_iff,y,map_one]
    exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩
  have data : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v,
      (α g).charpoly = (β g).charpoly ∧ PureAt α g := by
    rintro v hv _ ⟨s,hs,g,hg,rfl⟩
    obtain ⟨U,h,k,b⟩ := roots v (a.unr v hv)
    have o := h.2 s hs g hg
    have z := k.2 s hs g hg
    refine ⟨matrixPlace.compare_roots κ ι _ _ (by rw [x,y,z,o]),?_⟩
    intro w hw
    rw [← x,matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map] at o
    have eq := b _ (o ▸ Multiset.mem_map_of_mem κ.toRingHom hw) κ.symm.toRingHom
    change ‖κ.symm (κ w)‖ = 1 at eq
    rwa [κ.symm_apply_apply] at eq
  have src : OpenPure S α := ⟨fun v hv g hg => (c₁ _).mpr (a.outside v hv g hg),
    fun v hv g hg => (data v hv g hg).2⟩
  have tgt : OpenPure S β := by
    constructor
    · rintro v hv g ⟨s,hs,hg⟩
      exact (d₁ _).mpr ((un v).mpr (a.unr v hv) s hs g hg)
    intro v hv g hg z hz
    rw [← (data v hv g hg).1] at hz
    exact src.pure v hv g hg z hz
  obtain ⟨r,hr,_,k⟩ := a.orders
  apply a.of_inertia
  intro v g hg h
  apply (d₁ _).mp
  exact facts.inertia hK hl hm c d src tgt (fun v hv g hg => (data v hv g hg).1)
    hr (fun v hv g hg => (c₁ _).mpr (k v hv g hg)) v g hg ((c₁ _).mpr h)

theorem LocalFactors.transfer_rank {n : ℕ} (facts : LocalFactors)
    (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (κ : ℂ ≃+* PadicAlgCl l) (ι : ℂ ≃+* PadicAlgCl m)
    (σ : Gal K l n) (π : Gal K m n)
    (a : FiniteTame S σ.ρ)
    (un : ∀ v : P ka K, π.Unr v ↔ σ.Unr v)
    (roots : ∀ v : P ka K, σ.Unr v → ∃ U, σ.HasFrobeniusRootsAt v U ∧
      π.HasFrobeniusRootsAt v (U.map (κ.symm.trans ι)) ∧
      ∀ z ∈ U, ∀ io : PadicAlgCl l →+* ℂ, ‖io z‖ = 1) :
    FiniteTame S π.ρ := by
  obtain ⟨V,_,_,_,e⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : FiniteDimensional ℂ V), n = finrank ℂ V :=
    ⟨Fin n → ℂ,inferInstance,inferInstance,inferInstance,by simp⟩
  subst n
  exact facts.transfer (V := V) hK hl hm κ ι σ π a un roots

/-- The part of the inertia condition needed in the Euler estimate. -/
def WildFree {n : ℕ} (S : Finset (P ka K)) (σ : Gal K l n) : Prop :=
  ∀ (p : ℕ), IsFunctionFieldCharPrimeToEll l p ka K →
    ∀ g ∈ WildInertiaOver p (B2.sS S), σ.ρ g = 1

omit [Finite ka] in
theorem FiniteTame.wildFree {n : ℕ} {σ : Gal K l n} (a : FiniteTame S σ.ρ) : WildFree S σ :=
  fun _ hp => a.wild hp

end CatLib.Frobenius.Gln
