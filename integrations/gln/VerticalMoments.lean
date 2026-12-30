/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:40:05 +08:00
-/
import integrations.gln.VerticalFamily

/-! # Iterating point sums in a fibration of curves

First sum along the fiber over each point of the base. The signed
sum of the two resulting cohomology traces can then be summed on
the base, using the same maps at every coefficient place.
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


namespace VerticalFamily

theorem sum_exists (H : VerticalFamily S D E p q) (hp : ℓ ≠ p) (hq : 1 < q)
    (T : PointSumMap E) (a : A) :
    ∃ g : PointSumMap D, ∀ {t : ℕ} [Fact t.Prime] {ι : ℂ ≃+* PadicAlgCl t}, t ≠ p →
      S.base.Recovers ι.toRingHom T (f a) → S.total.Recovers ι.toRingHom g a := by
  choose C F card lift tests using fun x : E => H.curve x.val.1 x.val.2 x.property
  let g : (D → ℕ+ → ℂ) →+ (E → ℕ+ → ℂ) :=
    { toFun := fun a u => AffineCurve.sumMap (tests u) (F u) hp a
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  refine ⟨T.comp g,?_⟩
  intro t _ ι ht base V _ _ _ ρ c R hr bounds
  have := H.finite ht c
  have : FiniteDimensional ℂ (adicH1 ι.toRingHom (pull ρ (j.comp i))) :=
    Module.Finite.of_surjective (adicCocycles.mkClass _ _) adicCocycles.onto
  refine S.recover_step base c hr hq ?_ ?_ ?_
  · intro y d m
    let x : E := ⟨(y,d),m⟩
    have b : (C x).Bounded ρ (R^d) := (tests x).bound ht (scaled d bounds)
    have e : f ((C x).map (F x).lift) = y := lift x
    rw [← e,S.directZero_comp]
    exact (F x).invariant_bound S.fiber ht (pow_pos hr _).le b
  · intro y d m
    let x : E := ⟨(y,d),m⟩
    have b : (C x).Bounded ρ (R^d) := (tests x).bound ht (scaled d bounds)
    have e : f ((C x).map (F x).lift) = y := lift x
    rw [← e,S.directOne_comp]
    intro z hz
    have w := (F x).weight_bound S.fiber ht c (compact_coefficients c) (pow_pos hr _).le b z hz
    rw [card x,Nat.cast_pow] at w
    exact scaled_bound (Nat.zero_lt_of_lt hq) hr w
  funext x n
  change AffineCurve.sumMap (tests x) (F x) hp (pointMoments D ρ) n =
    character (S.directZero ρ) (x.val.1 ^ n.val) - character (S.directOne c) (x.val.1 ^ n.val)
  rw [AffineCurve.moment_trace _ _ _ S.fiber ht c,← lift x,character,character,
    map_pow (S.directZero ρ),map_pow (S.directOne c),
    S.directZero_comp,S.directOne_comp]
  rfl

end VerticalFamily

end CatLib.Frobenius.Gln
