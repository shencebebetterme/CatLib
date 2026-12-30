/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:37:53 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ScalarProducts
public import CatLib.FusionCategory.NearGroup.WeylNormalization

/-! # The scalar system forced by a near-group associator -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace Scalars

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Pull back along a change of group labels. -/
def comap (p : Scalars G) (f : H ≃+ G) : Scalars H where
  pair x y := p.pair (f x) (f y)
  phase x := p.phase (f x)
  turn := p.turn
  vacuum := p.vacuum
  core x := p.core (f x)

omit [AddCommGroup G] in
@[ext] theorem ext {p q : Scalars G} (pair : ∀ i j, p.pair i j = q.pair i j)
    (phase : ∀ i, p.phase i = q.phase i) (turn : p.turn = q.turn)
    (vacuum : p.vacuum = q.vacuum) (core : ∀ i, p.core i = q.core i) : p = q := by
  have e := funext fun i => funext (pair i)
  have a := funext phase
  have b := funext core
  cases p
  cases q
  congr

variable [Fintype G] (p : Scalars G)

/-- Necessary scalar equations. Opposite coefficients are paired algebraically,
so that the system also applies to nonunitary categories. -/
structure Equations : Prop where
  pair_zero (i : G) : p.pair 0 i = 1
  pair_symm (i j : G) : p.pair i j = p.pair j i
  pair_add (i j k : G) : p.pair (i+j) k = p.pair i k * p.pair j k
  separates (i : G) (row : ∀ j, p.pair i j = 1) : i = 0
  phase_zero : p.phase 0 = 1
  phase_add (i j : G) : p.phase (i+j) = p.pair i j * (p.phase i * p.phase j)
  phase_neg (i : G) : p.phase (-i) = p.phase i
  phase_square (i : G) : p.phase i ^ 2 = p.pair i i
  mass : p.vacuum ^ 2 + p.vacuum = (Fintype.card G : ℂ)⁻¹
  origin : p.core 0 = -p.vacuum
  fourier (l : G) : p.turn * (∑ i, p.pair (-i) l * p.core i) = p.phase l * p.core l
  gauss : p.turn ^ 3 * (∑ i, (p.phase i)⁻¹) = (Fintype.card G : ℂ)⁻¹
  opposite (l : G) (hl : l ≠ 0) : p.phase l * p.core l * p.core (-l) = (Fintype.card G : ℂ)⁻¹

variable {p}

theorem Equations.pair_zero' (h : p.Equations) (i : G) : p.pair i 0 = 1 := by
  rw [h.pair_symm,h.pair_zero]

theorem Equations.pair_add' (h : p.Equations) (i j k : G) :
    p.pair i (j+k) = p.pair i j * p.pair i k := by
  rw [h.pair_symm,h.pair_add,h.pair_symm j i,h.pair_symm k i]

theorem Equations.core_sum (h : p.Equations) :
    p.turn * (∑ i, p.core i) = -p.vacuum := by
  simpa [h.pair_zero',h.origin,h.phase_zero] using h.fourier 0

theorem Equations.comap [Fintype H] (h : p.Equations) (f : H ≃+ G) :
    (p.comap f).Equations := by
  have c := Fintype.card_congr f.toEquiv
  refine ⟨?_,fun i j => h.pair_symm _ _,?_,?_,?_,?_,?_,fun i => h.phase_square _,?_,?_,?_,?_,?_⟩
  · simp [Scalars.comap,h.pair_zero]
  · simp [Scalars.comap,map_add,h.pair_add]
  · intro i row
    apply f.injective
    rw [map_zero]
    apply h.separates
    exact f.surjective.forall.mpr row
  · simp [Scalars.comap,h.phase_zero]
  · simp [Scalars.comap,map_add,h.phase_add]
  · simp [Scalars.comap,h.phase_neg]
  · rw [c]
    exact h.mass
  · simp [Scalars.comap,h.origin]
  · intro l
    simpa [Scalars.comap] using
      (show p.turn * (∑ i, p.pair (-(f i)) (f l) * p.core (f i)) =
          p.phase (f l) * p.core (f l) by
        exact (congrArg (p.turn * ·) (Equiv.sum_comp f.toEquiv
          (fun x => p.pair (-x) (f l) * p.core x))).trans (h.fourier (f l)))
  · simp only [Scalars.comap,c]
    exact (congrArg (p.turn ^ 3 * ·) (Equiv.sum_comp f.toEquiv
      (fun x => (p.phase x)⁻¹))).trans h.gauss
  · intro l hl
    simpa [Scalars.comap,c] using h.opposite (f l) ((map_ne_zero_iff f f.injective).mpr hl)

end Scalars

variable {I M G D : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [Unique D] {N : Rules I M} {S : NearGroup N G}
  {R : N.Recoupling ℂ} {coord : G × D ≃ M}

theorem WeylForm.scalar_equations (h : S.WeylForm R coord)
    (vac : S.cross R 0 0 ≠ 0) {ε : ℂ} (sign : ε ^ 2 = 1)
    (mass : (Fintype.card G : ℂ) * S.cross R 0 0 ^ 2 +
      ε * (Fintype.card M : ℂ) * S.cross R 0 0 = 1) :
    (S.scalars R coord).Equations := by
  have c : Fintype.card M = Fintype.card G := Fintype.card_congr (singleLabel coord).symm
  rw [h.scalar_sign vac sign mass,c,one_mul] at mass
  have m : S.cross R 0 0 ^ 2 + S.cross R 0 0 = (Fintype.card G : ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [mul_add,mass]
  exact ⟨S.gXg_zero R,h.symmetric,h.gXg_add,h.separates,scalar_zero,h.scalar_add,
    h.scalar_neg vac,h.scalar_square vac,m,h.scalar_origin vac,h.scalar_fourier vac,
    (h.scalar_gauss vac).trans m,fun _ hl => (h.scalar_opposite vac hl).trans m⟩

end CatLib.FusionMultiplicity.NearGroup
