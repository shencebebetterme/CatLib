/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:50:53 +08:00
-/
import integrations.gln.CurveMoments
import CatLib.FusionCategory.Frobenius.FiberInduction

/-! # Vertical curves in a family

Use the fiber over each closed point of the base. Its larger constant
field accounts for the degree in the weight bound. No irreducibility
hypothesis is used on the fibers.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {M B Q A U : ProfiniteGrp.{0}} {V W : Type}
  {p ℓ t q : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* B} {π : B →* Q} {j : B →* A} {k : Q →* U} {f : A →* U}
  {D : Set (A × ℕ)} {E : Set (U × ℕ)} {S : FiberSequence j k i π f}

/-- Geometric data for the fibers at the tested points. -/
structure VerticalFamily (S : FiberSequence j k i π f) (D : Set (A × ℕ))
    (E : Set (U × ℕ)) (p q : ℕ) : Prop where
  nonempty : E.Nonempty
  curve : ∀ u d, (u,d) ∈ E → ∃ (C : AffineCurve (j.comp i) p) (F : C.Constants),
    Nat.card C.k = q^d ∧ f (C.map F.lift) = u ∧ C.Points (overDegree D d)

namespace VerticalFamily

variable (H : VerticalFamily S D E p q)

include H in
theorem finite (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) :
    FiniteDimensional ℂ (adicCocycles κ.toRingHom (pull ρ (j.comp i))) := by
  obtain ⟨⟨u,d⟩,m⟩ := H.nonempty
  obtain ⟨C,_⟩ := H.curve u d m
  exact AffineCurve.finite_cycles (C := C) S.fiber hp c

include H in
theorem invariants (hp : ℓ ≠ p) (a : PureOver D ρ) : PureOver E (S.directZero ρ) := by
  intro u d m
  obtain ⟨C,F,_,rfl,h⟩ := H.curve u d m
  unfold PureAt
  rw [S.directZero_comp]
  exact F.invariant_pure S.fiber hp (h.pure (fun g m hx => a g (d*m) hx))

include H in
theorem bounded (hp : ℓ ≠ p) (hq : 0 < q)
    (c : PlaceContinuous κ.toRingHom ρ) (a : PureOver D ρ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ (j.comp i)))] :
    BoundedOver E (S.directOne c) (middleRadius q) := by
  intro u d m
  obtain ⟨C,F,b,rfl,h⟩ := H.curve u d m
  rw [S.directOne_comp]
  intro z hz
  have e := F.h1_bound S.fiber curveTheorems hp c (compact_coefficients c) (h.pure (fun g m hx => a g (d*m) hx)) z hz
  rw [b,Nat.cast_pow] at e
  exact middleRadius_pow hq e

include H in
theorem matching (hp : ℓ ≠ p) (ht : t ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : PureOver D ρ) (b : PureOver D τ) (h : MatchingAt D ρ τ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ (j.comp i)))]
    [FiniteDimensional ℂ (adicH1 ι.toRingHom (pull τ (j.comp i)))] :
    MatchingAt E (S.directZero ρ) (S.directZero τ) ∧
      MatchingAt E (S.directOne c) (S.directOne d) := by
  have e (u n) (m : (u,n) ∈ E) :
      (S.directZero ρ u).charpoly = (S.directZero τ u).charpoly ∧
      (S.directOne c u).charpoly = (S.directOne d u).charpoly := by
    obtain ⟨C,F,_,rfl,z⟩ := H.curve u n m
    rw [S.directZero_comp,S.directZero_comp,S.directOne_comp,S.directOne_comp]
    exact F.spectra S.fiber hp ht c (compact_coefficients c) d (compact_coefficients d)
      (z.pure fun g m hx => a g (n*m) hx) (z.pure fun g m hx => b g (n*m) hx)
      (z.matching fun g m hx => h g (n*m) hx)
  exact ⟨fun u d m => (e u d m).1,fun u d m => (e u d m).2⟩

include H in
theorem induction_step (hp : ℓ ≠ p) (ht : t ≠ p) (hq : 0 < q) {a : A}
    (base : S.base.ComparesFirst κ.toRingHom ι.toRingHom E (f a) (middleRadius q))
    (test : S.base.ComparesInvariants κ.toRingHom ι.toRingHom E (f a) (middleRadius q)) :
    S.total.ComparesFirst κ.toRingHom ι.toRingHom D a (middleRadius q) := by
  intro V W _ _ _ _ _ _ ρ τ c d u v x y e
  have := H.finite (κ := κ) hp c
  have := H.finite (κ := ι) ht d
  have : FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ (j.comp i))) :=
    Module.Finite.of_surjective (adicCocycles.mkClass _ _) adicCocycles.onto
  have : FiniteDimensional ℂ (adicH1 ι.toRingHom (pull τ (j.comp i))) :=
    Module.Finite.of_surjective (adicCocycles.mkClass _ _) adicCocycles.onto
  obtain ⟨e₀,e₁⟩ := H.matching hp ht c d x y e
  exact S.step base test c d u v (H.invariants hp x) (H.invariants ht y) e₀
    (H.bounded hp hq c x) (H.bounded ht hq d y) e₁

end VerticalFamily

end CatLib.Frobenius.Gln
