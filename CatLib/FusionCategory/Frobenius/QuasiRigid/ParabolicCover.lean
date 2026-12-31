/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:25:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedWeights

/-! # Detecting a parabolic eigenclass on an open subgroup
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {A B M F V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [Group M] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [IsTopologicalGroup M] [TotallyDisconnectedSpace M]
  [Group F] [Finite F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p q n ℓ : ℕ} [Fact ℓ.Prime] [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {j : B →* A} {s : M →* B} {f : A →* F} {ρ : Representation ℂ A V}
  {D : Set M} {t : M} {a : A} {l : ℂ}

theorem KernelInclusion.marked_lower {S : Set M} (h : KernelInclusion s (f.comp j)) (N : NormalInclusion j)
    (L : NormalInclusion (j.comp s)) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ j)) (c : PlaceContinuous κ.toRingHom ρ)
    (hp : ℓ ≠ p) (hq : 0 < q) (hn : 0 < n)
    (res : MarkedResidues ℓ S D t) (wild : Primary p ((t^q)⁻¹ * L.action a t))
    (st : ∀ g ∈ D, L.action (a^n) g ∈ D)
    (triv : pull ρ j (s t) = 1 ∧ eval (s t) z = 0)
    (off : ∀ g ∈ S, pull ρ j (s g) = 1)
    (loc : ∀ g ∈ D, ExactAt z (s g))
    (small : ∀ g, nearOne (matrixPlace V κ (pull ρ j (s g))) ∧
      nearOne (matrixPlace (V × ℂ) κ ((P.pullForm j).extension z (s g))))
    (upper : WeightSource (q^n)
      ((L.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp L.continuous) (a^n))
      (vanishingClasses κ.toRingHom (pull ρ (j.comp s)) S))
    (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ j) z)) :
    middleRadius q ≤ ‖l‖ := by
  let w := (CoefficientMap.restrict (pull ρ j) h.cont).cocycle κ.toRingHom z
  have e := h.restrict_eigen N L c n ev
  rw [CoefficientMap.first_class] at e
  have k := (P.pullForm (j.comp s)).extension_trivial w triv.1 triv.2
  have ce := (P.pullForm (j.comp s)).continuous_extension w (c.comp L.continuous)
  have scale := L.tame_eval hp wild ce k (fun g => (small g).2) n
  have u := L.marked_lower P w c (pow_pos hq n) res triv off
    (fun g m => loc _ m) (fun g => (small g).1) (fun g => (small g).2) st
    (fun y _ => scale y) (fun _ _ m x => upper.bound m x) e
  rw [middleRadius_power,norm_pow] at u
  exact (pow_le_pow_iff_left₀ (middleRadius_pos hq).le (norm_nonneg _) hn.ne').mp u

end CatLib.Frobenius.External.Companion
