/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:47:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialSplitting
public import CatLib.FusionCategory.Frobenius.ChamberSpecialization

/-! # Integral formulas for the five face tests
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
open Axes Growth Growth.Association Growth.Association.Move Growth.Torus groupCohomology
open Sphere Hodge Hodge.Weighted External
variable {r n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Axes V]
  [FiniteDimensional ℂ V] {R : Ω → Representation ℂ (Ordered r n) V}
  {S : Set (Ordered r n)} [Finite S]
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

variable (Q : Packets n) (a : Evaluator x R S) (φ : Point κ)

omit [FiniteDimensional ℂ V] in
theorem Action.difference (h : Action x R) (g : Ordered r n) {u : Ω → V}
    (k : Family x u) : Family x (fun z => diff (R z) (u z) g) :=
  ((h g).app k).sub k

open Table

omit [FiniteDimensional ℂ V] in
theorem table_eqs (h : Action x R) (i) :
    Family x (fun z => equations (a.fibre z κ) φ i) := by
  refine Family.hom fun v k => ?_
  exact ((a.family (i.1*i.2)).app k.fst).sub
    (((h i.1).app ((a.family i.2).app k.fst)).add ((a.family i.1).app k.fst))

omit [FiniteDimensional ℂ V] in
theorem table_columns (h : Action x R) (g : Ordered r 4) :
    Family x (fun z => coefficient Q (a.fibre z κ) φ g) := by
  refine Family.hom fun v k => Family.pi fun i => ?_
  have b (l) := (a.family l).app k.fst
  rcases i with f|i
  · exact Family.zero.pair (Family.zero.pair
      ((b (onSide Q r f g)).sub (b (onSide Q r f (Four.turnPair r g)))))
  let w := route Q r i
  have d := h.difference (w g) k.snd
  exact (h.difference (w (Four.zero r)) (b (w g))).pair
    ((h.difference (w (Four.zero r)) d).pair (h.difference (w (Four.one r)) d))

omit [FiniteDimensional ℂ V] in
theorem table_target (h : Action x R) :
    Family x (fun z => rhs Q (a.fibre z κ) φ) := by
  refine Family.hom fun v k => Family.pi fun i => ?_
  have b (l) := (a.family l).app k.fst
  rcases i with f|i
  · exact (b (leftLoop Q r f)).pair ((b (rightLoop Q r f)).pair Family.zero)
  let w := route Q r i
  exact (b (w (Four.zero r))).pair
    ((h.difference (w (Four.zero r)) k.snd).pair (h.difference (w (Four.one r)) k.snd))

omit [FiniteDimensional ℂ V] in
theorem table_vertices (h : Action x R) : Family x (fun z => vertices Q (R z)) := by
  refine Family.hom fun u k => Family.pi fun i => ?_
  rcases i with f|i
  · exact (h.difference (leftLoop Q r f) (k.get (Weighted.first f))).pair
      ((h.difference (rightLoop Q r f) (k.get (last f))).pair
        ((k.get (last f)).sub (k.get (Weighted.first f))))
  exact Family.zero

end CatLib.Frobenius.Deformation
