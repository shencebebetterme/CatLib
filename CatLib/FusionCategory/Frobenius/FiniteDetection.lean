/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:21:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricCosets
public import CatLib.FusionCategory.Frobenius.PowerRigidity

/-! # Eigenclasses detected on finite quotients

The map of geometric groups need only be surjective modulo the
subgroup chosen for the class. The two Frobenius lifts may differ
by a geometric element. Finiteness on the target follows from the
open comparison, independently of the detecting map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {A B Q U V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q] [T2Space Q]
  [FiniteDimensional ℂ V]

omit [T2Space Q] [FiniteDimensional ℂ V] in
theorem NormalInclusion.pull_values
    (R : NormalInclusion k) {a : U} {l : ℂ} (c : PlaceContinuous κ ρ)
    (z : adicCocycles κ (pull ρ k))
    (L : NormalInclusion j) (s : B →* Q) (t : A →* U) (u : Continuous s) (v : Continuous t)
    (eq : ∀ x, t (j x) = k (s x)) (b : A) (same : ∃ g, t b = k g * a)
    (h : ¬∃ y, ∀ x, pull ρ k (s x) y - y = eval (s x) z)
    (ev : End.HasEigenvector ((R.coefficients ρ).h1 (κ := κ)
      (c.comp R.continuous) a) l (mkClass κ (pull ρ k) z)) :
    ∃ w : adicCocycles κ (pull (pull ρ t) j), (∀ x, eval x w = eval (s x) z) ∧
      End.HasEigenvector ((L.coefficients (pull ρ t)).h1 (κ := κ)
        ((c.comp v).comp L.continuous) b) l (mkClass κ (pull (pull ρ t) j) w) := by
  obtain ⟨g,hg⟩ := same
  let f : CoefficientMap s (pull ρ k) (pull (pull ρ t) j) :=
    ⟨u,LinearMap.id,fun x y => congrArg (fun a => ρ a y) (eq x).symm⟩
  refine ⟨f.cocycle κ z,fun x => rfl,?_⟩
  have act (x) : s (L.action b⁻¹ x) = R.action (t b)⁻¹ (s x) := by
    apply R.injective
    rw [← eq,L.conjugate,map_mul,map_mul,map_inv,map_inv,eq,R.conjugate,map_inv]
  refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
  swap
  · intro e
    obtain ⟨w,hw⟩ := (class_zero _).mp e
    refine h ⟨w,fun x => ?_⟩
    change ρ (k (s x)) w - w = _
    rw [← eq]
    exact hw x
  have u₁ := f.natural (κ := κ) ((c.comp v).comp L.continuous) (c.comp R.continuous)
    (L.coefficients (pull ρ t)) (R.coefficients ρ) b (t b) (fun _ => rfl)
    (fun x => by rw [NormalInclusion.coefficients_act,act]; rfl) (mkClass κ (pull ρ k) z)
  rw [hg,map_mul,R.h1_trivial c,one_mul,End.mem_eigenspace_iff.mp ev.1,map_smul,
    CoefficientMap.first_class] at u₁
  exact u₁

theorem NormalInclusion.detect_values [TotallyDisconnectedSpace Q] [IsTopologicalGroup Q]
    (R : NormalInclusion k) {a : U} {l : ℂ} (c : PlaceContinuous κ ρ)
    (z : adicCocycles κ (pull ρ k))
    (ev : End.HasEigenvector ((R.coefficients ρ).h1 (κ := κ)
      (c.comp R.continuous) a) l (mkClass κ (pull ρ k) z)) :
    ∃ N : OpenNormalSubgroup Q, ∀ (L : NormalInclusion j) (s : B →* Q) (t : A →* U)
      (_ : Continuous s) (v : Continuous t), (∀ x, t (j x) = k (s x)) → FullMod N s →
      ∀ b : A, (∃ g, t b = k g * a) →
      ∃ w : adicCocycles κ (pull (pull ρ t) j), (∀ x, eval x w = eval (s x) z) ∧
        End.HasEigenvector ((L.coefficients (pull ρ t)).h1 (κ := κ)
          ((c.comp v).comp L.continuous) b) l (mkClass κ (pull (pull ρ t) j) w) := by
  obtain ⟨N,h⟩ := adicCocycles.nonzero_mod z (c.comp R.continuous) ev.2
  refine ⟨N,?_⟩
  intro L s t u v eq m b same
  exact R.pull_values c z L s t u v eq b same (h s m) ev

theorem NormalInclusion.detect [TotallyDisconnectedSpace Q] [IsTopologicalGroup Q]
    (R : NormalInclusion k) {a : U} {l : ℂ} (c : PlaceContinuous κ ρ)
    (z : adicCocycles κ (pull ρ k))
    (ev : End.HasEigenvector ((R.coefficients ρ).h1 (κ := κ)
      (c.comp R.continuous) a) l (mkClass κ (pull ρ k) z)) :
    ∃ N : OpenNormalSubgroup Q, ∀ (L : NormalInclusion j) (s : B →* Q) (t : A →* U)
      (_ : Continuous s) (v : Continuous t), (∀ x, t (j x) = k (s x)) → FullMod N s →
      ∀ b : A, (∃ g, t b = k g * a) →
      ∃ w : adicCocycles κ (pull (pull ρ t) j), (∀ x, s x = 1 → eval x w = 0) ∧
        End.HasEigenvector ((L.coefficients (pull ρ t)).h1 (κ := κ)
          ((c.comp v).comp L.continuous) b) l (mkClass κ (pull (pull ρ t) j) w) := by
  obtain ⟨N,h⟩ := R.detect_values (j := j) c z ev
  refine ⟨N,?_⟩
  intro L s t u v e m b hb
  obtain ⟨w,hw,q⟩ := h L s t u v e m b hb
  exact ⟨w,fun x hx => by rw [hw,hx,eval_one],q⟩

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl p}
  {μ : ℂ ≃+* PadicAlgCl ℓ} {X : Set U} {E : Set (A × ℕ)} {τ : Representation ℂ U V}

omit [T2Space U] [CompactSpace Q] [T2Space Q] in
theorem FrobeniusMap.finite_target (F : FrobeniusMap j k s t) {a : A} {r : ℝ}
    (pts : ∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X)
    (independence : F.source.ComparesFirst ι.toRingHom μ.toRingHom E a r)
    (c : PureSimple k X ι ρ) (d : PureSimple k X μ τ)
    (eq : ∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly) :
    FiniteDimensional ℂ (adicH1 μ.toRingHom (pull (τ.linHom τ) k)) := by
  have poly : MatchingAt E (pull (ρ.linHom ρ) t) (pull (τ.linHom τ) t) := by
    intro x n m
    have e := inverse_of_charpoly (eq _ (pts x n m))
    rw [inv_inv] at e
    exact adjoint_match e
  obtain ⟨_,_,_⟩ := independence (F.cont c.cont.linHom) (F.cont d.cont.linHom)
    (F.projections c) (F.projections d) (FrobeniusMap.pure pts c) (FrobeniusMap.pure pts d) poly
  exact Module.Finite.of_injective _ (F.injective _ μ.toRingHom)

end CatLib.Frobenius.External.Companion
