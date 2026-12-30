/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:53:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberRetraction
public import CatLib.FusionCategory.Frobenius.EigenvalueExact

/-! # Comparing strict bounds through a family of curves

The only finite dimensionality required in degree one is on
the fiber. On the base we compare eigenvectors one at a time.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
set_option synthInstance.maxHeartbeats 8000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}

namespace FiberSequence

variable (S : FiberSequence j k i q p)
variable [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
variable [T2Space B] [IsTopologicalGroup B]

local notation "L" => S.directZero ρ

variable [CompactSpace B] [CompactSpace Q] [T2Space U] [IsTopologicalGroup U] [CompactSpace A]
    [FiniteDimensional ℂ V] (c : PlaceContinuous κ ρ)
    [FiniteDimensional ℂ (adicCocycles κ (pull ρ (j.comp i)))] {a : A} {r : ℝ}

theorem below_iff (h : InvariantProjections ρ) (e : S.Stable a) :
    S.total.Below c a r ↔ S.base.Below (S.continuous_zero c) (p a) r ∧
      StrictBound ((S.base.coefficients (S.directOne c)).h0 (p a)) r := by
  have d : PlaceContinuous κ (pull L k) := (S.continuous_zero c).comp S.base.continuous
  obtain ⟨u,l,m⟩ := S.retraction c d a e h
  exact StrictBound.split (r := u) (f := (S.inflate ρ).first κ) (g := S.restrictOne c) (R := r)
    (a := (S.base.coefficients (S.directZero ρ)).h1 d (p a))
    (b := (S.total.coefficients ρ).h1 (S.total_cont c) a)
    (c := (S.base.coefficients (S.directOne c)).h0 (p a)) l (S.onto_arithmetic c h) (S.exact c)
    (S.equivariant_inflate c d a) (S.equivariant_restriction c a) m

variable {W K' : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [NormedField K'] {ι : ℂ →+* K'} {τ : Representation ℂ A W} (d : PlaceContinuous ι τ)
    [FiniteDimensional ℂ (adicCocycles ι (pull τ (j.comp i)))]

theorem bound_step (h : InvariantProjections ρ) (g : InvariantProjections τ)
    (e : S.Stable a)
    [FiniteDimensional ℂ (adicH1 κ (pull ρ (j.comp i)))]
    [FiniteDimensional ℂ (adicH1 ι (pull τ (j.comp i)))]
    (base : S.base.Below (S.continuous_zero c) (p a) r →
      S.base.Below (S.continuous_zero d) (p a) r)
    (fiber : (S.base.invariantRoots (S.directOne c) (p a)).filter (fun z => r ≤ ‖z‖) =
      (S.base.invariantRoots (S.directOne d) (p a)).filter (fun z => r ≤ ‖z‖))
    (b : S.total.Below c a r) : S.total.Below d a r := by
  obtain ⟨u,v⟩ := (S.below_iff (r := r) c h e).mp b
  exact (S.below_iff (r := r) d g e).mpr ⟨base u,StrictBound.of_matching
    (a := (S.base.coefficients (S.directOne c)).h0 (p a))
    (b := (S.base.coefficients (S.directOne d)).h0 (p a)) fiber v⟩

end FiberSequence

end CatLib.Frobenius.External.Companion
