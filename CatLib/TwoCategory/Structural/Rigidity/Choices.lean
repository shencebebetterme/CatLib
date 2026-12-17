/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:19:08 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Lifting
public import CatLib.TwoCategory.Pointed.Pentagon.Fibres

/-! # Finiteness and lifting of monoidal maps on scalar skeletons

A comparison between two pentagonators need not be a three-cocycle.
Ratios of comparisons are three-cocycles. This suffices to lift
the compatible unital modifications, including their precise special
fibres, and to count the lifts modulo these modifications.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

universe u w
section Lifting

variable {G H A B : Type*} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {M : Model G A} {N : Model H A} {l : G →* H} {F K : Gauge M N l}

theorem change_map (f : A →* B) (E : Change F K) :
    Nonempty (Change (mapGauge f F) (mapGauge f K)) := by
  apply (change_iff _ _).mpr
  obtain ⟨t,h⟩ := (change_iff F K).mp ⟨E⟩
  refine ⟨fun a b => f (t a b),fun a b c => ?_⟩
  simp only [mapGauge_scalar,h a b c,associatorCoboundary,map_mul,map_div]

variable [Fintype G] {f : A →* B}
  (surj : Function.Surjective f) (root : LiftsPowerRoots f (Fintype.card G))

include surj root in
/-- Lift a specified unital modification of tensorators. The special fibre of
the lifted modification agrees on every pair, including the unit pairs. -/
theorem lift_change (E : Change (mapGauge f F) (mapGauge f K)) :
    ∃ t : Change F K, ∀ a b, f (t.iso.scalar a b) = E.iso.scalar a b := by
  have he := (E.iso.compatible_iff _ _).mp E.square
  have h : IsAssociatorGauge (fun a b c => f (F.ratio K a b c))
      (fun a b c => f (K.ratio K a b c)) E.iso.scalar := by
    intro a b c
    simp only [Gauge.ratio,map_div,← mapGauge_scalar,he a b c,div_mul_eq_mul_div]
  obtain ⟨s,hs,red⟩ := root.lift_gauge surj (F.ratio_cocycle K) (K.ratio_cocycle K) h
  have g : IsAssociatorGauge F.iso.scalar K.iso.scalar s := by
    intro a b c
    simpa only [Gauge.ratio,div_mul_eq_mul_div,div_left_inj] using hs a b c
  let t (a b : G) := s a b / s 1 1
  refine ⟨⟨adjust l t, ⟨?_,?_⟩, (Adjustment.compatible_iff _ F K).mpr ?_⟩,?_⟩
  · intro a
    change s 1 a / s 1 1 = 1
    simpa [F.normalized.left,K.normalized.left,associatorCoboundary,eq_div_iff_mul_eq']
      using (g 1 1 a).symm
  · intro a
    change s a 1 / s 1 1 = 1
    apply div_eq_one.mpr
    simpa [F.normalized.middle,K.normalized.middle,associatorCoboundary,eq_div_iff_mul_eq']
      using g a 1 1
  · intro a b c
    change F.iso.scalar a b c = K.iso.scalar a b c * associatorCoboundary t a b c
    rw [g]
    simp only [t,associatorCoboundary,div_mul_div_comm,div_div_div_cancel_right]
  · intro a b
    have e : E.iso.scalar 1 1 = 1 := E.unital.left 1
    change f (s a b / s 1 1) = E.iso.scalar a b
    rw [map_div,red,red,e,div_one]

include surj root in
/-- A deformation of a given monoidal comparison is trivial through
a unital tensorator modification equal to the identity on the special fibre. -/
theorem change_same_reduction (red : mapGauge f F = mapGauge f K) :
    ∃ t : Change F K, ∀ a b, f (t.iso.scalar a b) = 1 := by
  let E : Change (mapGauge f F) (mapGauge f K) :=
    ⟨adjust l (fun _ _ => 1),⟨fun _ => rfl,fun _ => rfl⟩,
      (Adjustment.compatible_iff _ _ _).mpr (by
        rw [red]
        intro a b c
        change _ = _ * associatorCoboundary (fun _ _ => 1) a b c
        simp [associatorCoboundary])⟩
  exact lift_change surj root E

end Lifting

variable {G A B : Type u} {H : Type w} [Group G] [Group H] [CommGroup A] [CommGroup B]
  (M : Model G A) (N : Model H A) (l : G →* H) {f : A →* B}

section Reduction
variable [Fintype G]

/-- Specialization is bijective on classes of monoidal maps, without choosing
a base point or assuming any such map exists. -/
def reductionEquiv (surj : Function.Surjective f) (root : LiftsPowerRoots f (Fintype.card G)) :
    Quotient (changeSetoid M N l) ≃
      Quotient (changeSetoid (mapModel f M) (mapModel f N) l) := by
  let r : Quotient (changeSetoid M N l) →
      Quotient (changeSetoid (mapModel f M) (mapModel f N) l) :=
    Quotient.map (mapGauge f) (fun _ _ ⟨e⟩ => change_map f e)
  apply Equiv.ofBijective r
  constructor
  · intro X Y
    induction X using Quotient.inductionOn with | _ F =>
      induction Y using Quotient.inductionOn with | _ K =>
        intro h
        have he : Nonempty (Change (mapGauge f F) (mapGauge f K)) := Quotient.exact h
        obtain ⟨t,_⟩ := lift_change surj root he.some
        exact Quotient.sound ⟨t⟩
  · intro X
    induction X using Quotient.inductionOn with | _ E =>
      obtain ⟨F,rfl⟩ := lift_gauge surj root E
      exact ⟨Quotient.mk _ F,rfl⟩

/-- Reduction is a bijection on fixed-degree gauge classes of models. -/
def modelEquiv (surj : Function.Surjective f) (root : LiftsPowerRoots f (Fintype.card G)) :
    Quotient (gaugeSetoid G A) ≃ Quotient (gaugeSetoid G B) := by
  let r : Quotient (gaugeSetoid G A) → Quotient (gaugeSetoid G B) :=
    Quotient.map (mapModel f) (fun _ _ ⟨F⟩ => ⟨mapGauge f F⟩)
  apply Equiv.ofBijective r
  constructor
  · intro X Y
    induction X using Quotient.inductionOn with | _ L =>
      induction Y using Quotient.inductionOn with | _ K =>
        intro h
        have he : Nonempty (Gauge (mapModel f L) (mapModel f K) (MonoidHom.id G)) :=
          Quotient.exact h
        obtain ⟨F,_⟩ := lift_gauge surj root he.some
        exact Quotient.sound ⟨F⟩
  · intro X
    induction X using Quotient.inductionOn with | _ L =>
      obtain ⟨K,rfl⟩ := lift_model surj root L
      exact ⟨Quotient.mk _ K,rfl⟩

/-- Corresponding specialization bijection on ordinary fourth cohomology. -/
def fourthEquiv (surj : Function.Surjective f) (root : LiftsPowerRoots f (Fintype.card G)) :
    groupCohomology (trivialAssociatorCoefficients G A) 4 ≃
      groupCohomology (trivialAssociatorCoefficients G B) 4 :=
  (gaugeClasses G A).symm.trans ((modelEquiv surj root).trans (gaugeClasses G B))

end Reduction

section Counting

variable {k : Type u} [Field k] [IsAlgClosed k] [Finite G]
  (X : Model G kˣ) (Y : Model H kˣ)

/-- The number of classes of comparisons of a given degree is finite,
including when the obstruction does not vanish. -/
theorem finite_lifts : Finite (Quotient (changeSetoid X Y l)) := by
  cases isEmpty_or_nonempty (Gauge X Y l) with
  | inl h => infer_instance
  | inr h =>
    let := finite_associator_cohomology G k
    exact Finite.of_equiv _ (liftClasses h.some).symm

/-- Finite map classes with the degree homomorphism allowed to vary. -/
theorem finite_maps [Finite H] :
    Finite (Σ l : G →* H, Quotient (changeSetoid X Y l)) := by
  let : Finite (G →* H) := Finite.of_injective (fun l : G →* H => (l : G → H))
    DFunLike.coe_injective
  let : ∀ l, Finite (Quotient (changeSetoid X Y l)) := fun l => finite_lifts l X Y
  infer_instance

end Counting
end CatLib.TwoCategory.Structural.Rigidity
