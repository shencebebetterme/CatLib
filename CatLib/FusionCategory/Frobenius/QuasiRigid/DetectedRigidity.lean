/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:00:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.UniformDetection
public import CatLib.FusionCategory.Frobenius.WeightSource
public import CatLib.FusionCategory.Frobenius.CoverDuality

/-! # Rigidity from one family of detecting curves

The markings in the target need not be stable under Frobenius.
Stability is used for the full set of punctures on the chosen curve.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

open Module LinearMap adicCocycles
variable {A B Q U V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q] [T2Space Q]
  [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ (adicH1 κ (pull ρ k))]

namespace NormalInclusion

omit [T2Space Q] [FiniteDimensional ℂ V] in
theorem Below.power {R : NormalInclusion k} {a : U} {c : PlaceContinuous κ ρ}
    {q n : ℕ} (h : R.Below c a (middleRadius q)) (hn : 0 < n) {g : Q} :
    R.Below c (k g * a^n) (middleRadius (q^n)) := by
  intro l x ev
  rw [map_mul,R.h1_trivial c,one_mul,map_pow] at ev
  obtain ⟨u,e,rfl⟩ := eigenvalue_of_power (End.hasEigenvalue_of_hasEigenvector ev)
  obtain ⟨v,hv⟩ := e.exists_hasEigenvector
  rw [norm_pow,middleRadius_power]
  exact pow_lt_pow_left₀ (h hv) (norm_nonneg u) hn.ne'

omit [T2Space Q] in
theorem local_test {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [TotallyDisconnectedSpace P] [CompactSpace P] {i : P →* Q}
    (R : NormalInclusion k) (ci : Continuous i) (fi : i.range.FiniteIndex)
    (c : PlaceContinuous κ ρ) :
    ∃ N : OpenNormalSubgroup P, ∀ {A B : Type} [Group A] [TopologicalSpace A]
      [Group B] [TopologicalSpace B] [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
      {j : B →* A} (L : NormalInclusion j) (s : B →* P) (t : A →* U)
      (_ : Continuous s) (v : Continuous t), (∀ x, t (j x) = k (i (s x))) → FullMod N s →
      ∀ (b : A) (D : Set B) (r : ℝ), (∀ x ∈ D, L.action b⁻¹ x ∈ D) →
      R.Below c (t b) r →
      (∀ {l : ℂ} {w : adicCocycles κ (pull (pull ρ t) j)}, (∀ x ∈ D, ExactAt w x) →
        End.HasEigenvector ((L.coefficients (pull ρ t)).h1 (κ := κ)
          ((c.comp v).comp L.continuous) b) l (mkClass _ _ w) → r ≤ ‖l‖) →
      LocalRigid κ (pull ρ k) ((i.comp s) '' D) := by
  obtain ⟨N,h⟩ := detect_cover (α := pull ρ k) ci fi (c.comp R.continuous)
  refine ⟨N,?_⟩
  intro A B _ _ _ _ _ _ _ j L f t uf v eq m b D r st upper lower
  let s := i.comp f
  have u : Continuous s := ci.comp uf
  change ∀ x, t (j x) = k (s x) at eq
  apply (R.coefficients ρ).local_rigid (c.comp R.continuous) (a := t b)
  · rintro _ ⟨x,hx,rfl⟩
    have q : s (L.action b⁻¹ x) = R.action (t b)⁻¹ (s x) := by
      apply R.injective
      rw [← eq,L.conjugate,map_mul,map_mul,map_inv,map_inv,eq,R.conjugate,map_inv]
    refine .inr ⟨_,⟨_,st _ hx,rfl⟩,1,?_⟩
    rw [one_mul,inv_one,mul_one,NormalInclusion.coefficients_act,← q]
    exact subset_closure (Subgroup.mem_zpowers _)
  intro l z loc ev
  have bad : ¬∃ y, ∀ x, pull ρ k (s x) y - y = eval (s x) z := by
    rintro ⟨y,e⟩
    exact ev.2 (h f m z y e)
  obtain ⟨w,hw,e⟩ := R.pull_values c z L s t u v eq b
    ⟨1,by rw [map_one,one_mul]⟩ bad ev
  refine (upper ev).not_ge (lower ?_ e)
  intro x hx
  obtain ⟨y,hy⟩ := loc _ ⟨x,hx,rfl⟩
  refine ⟨y,?_⟩
  change eval x w = ρ (t (j x)) y - y
  rw [hw,eq]
  exact hy

end NormalInclusion

end CatLib.Frobenius.External.Companion
