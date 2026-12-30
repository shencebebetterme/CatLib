/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:05:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShapiroCocycle
import CatLib.FusionCategory.Frobenius.FiniteRestriction

/-! # Frobenius weights on a finite cover

The power of Frobenius used upstairs belongs to the kernel of the
finite quotient. Evaluation at its identity is then equivariant.
A nonzero class remains nonzero by finite averaging.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {P B F V K : Type} [Group P] [TopologicalSpace P] [Group B] [TopologicalSpace B]
  [Group F] [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {s : P →* B} {f : B →* F} {α : Representation ℂ B V}
variable [Finite F]

include f in
theorem KernelInclusion.restrict_injective (h : KernelInclusion s f)
    (α : Representation ℂ B V) (κ : ℂ →+* K) :
    Function.Injective ((CoefficientMap.restrict α h.cont).first κ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨z,rfl⟩ := onto v
  rw [CoefficientMap.first_class,class_zero] at hv
  obtain ⟨u,hu⟩ := hv
  apply Subtype.ext
  refine Boundary.finite_restriction (A := Rep.of α) z.val f ⟨u,?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨p,rfl⟩ := h.ker.ge hb
  exact hu p

variable {A : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [CompactSpace P]
  {j : B →* A} {ρ : Representation ℂ A V} {t : A →* F}
  {a : A} {n q : ℕ} {D : Set B} {S : Set P}

omit [T2Space A] [IsTopologicalGroup A] [IsTopologicalGroup B]
  [CompactSpace B] [T2Space B] [CompactSpace P] in
theorem normal_action_comp (N : NormalInclusion j) (L : NormalInclusion (j.comp s))
    (g : A) (b : P) : s (L.action g b) = N.action g (s b) := by
  apply N.injective
  exact (L.conjugate g b).trans (N.conjugate g (s b)).symm

theorem KernelInclusion.weights [FiniteDimensional ℂ V]
    (h : KernelInclusion s (t.comp j)) (N : NormalInclusion j) (L : NormalInclusion (j.comp s))
    (c : PlaceContinuous κ ρ) (d : PlaceContinuous κ (regularTwist t ρ)) (a : A)
    (ha : t (a^n) = 1) (inertia : ∀ g ∈ D, ∀ b, ∃ p ∈ S, s p = b*g*b⁻¹)
    (w : WeightSource q ((N.coefficients (regularTwist t ρ)).h1 (κ := κ)
      (d.comp N.continuous) a) (vanishingClasses κ (pull (regularTwist t ρ) j) D)) :
    WeightSource (q^n) ((L.coefficients ρ).h1 (κ := κ) (c.comp L.continuous) (a^n))
      (vanishingClasses κ (pull ρ (j.comp s)) S) := by
  let g : CoefficientMap s (pull (regularTwist t ρ) j) (pull ρ (j.comp s)) :=
    h.evaluate (pull ρ j)
  refine w.map (g.first κ) n ?_ (h.shapiro_classes (pull ρ j) κ inertia)
  intro v
  rw [← map_pow]
  refine g.natural (c.comp L.continuous) (d.comp N.continuous) (L.coefficients ρ)
    (N.coefficients (regularTwist t ρ)) _ _ ?_ (normal_action_comp N L _) v
  intro u
  change ρ (a^n) (u 1) = ρ (a^n) (u (1 * t (a^n)))
  rw [ha,one_mul]

omit [IsTopologicalGroup B] [T2Space B] in
theorem KernelInclusion.restrict_eigen (h : KernelInclusion s (t.comp j))
    (N : NormalInclusion j) (L : NormalInclusion (j.comp s)) (c : PlaceContinuous κ ρ)
    (n : ℕ) {x : adicH1 κ (pull ρ j)} {l : ℂ} (ev : End.HasEigenvector
      ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a) l x) :
    End.HasEigenvector ((L.coefficients ρ).h1 (κ := κ) (c.comp L.continuous) (a^n))
      (l^n) ((CoefficientMap.restrict (pull ρ j) h.cont).first κ x) := by
  let g := CoefficientMap.restrict (pull ρ j) h.cont
  refine ⟨End.mem_eigenspace_iff.mpr ?_,fun e => ev.2 (h.restrict_injective _ _
    (e.trans (map_zero _).symm))⟩
  have k := g.natural (κ := κ) (c.comp L.continuous) (c.comp N.continuous)
    (L.coefficients ρ) (N.coefficients ρ) (a^n) (a^n) (fun _ => rfl)
    (normal_action_comp N L _) x
  rw [map_pow ((N.coefficients ρ).h1 _),ev.pow_apply,map_smul] at k
  exact k

end CatLib.Frobenius.External.Companion
