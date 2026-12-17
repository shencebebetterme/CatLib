/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:31:20 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Formal
public import CatLib.TwoCategory.Structural.Rigidity.Marked

/-! # Specialization of marked extensions

Specialization detects the obstruction and gives a bijection on
classes of extensions retaining the chosen neutral comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

universe u
variable {G H A B : Type u} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {i : G →* H} {M : Model G A} {f : A →* B}

namespace Marked

/-- Reduce both the ambient pentagonator and its marked comparison. -/
def reduce (f : A →* B) (X : Marked i M) : Marked i (mapModel f M) :=
  ⟨mapModel f X.1,mapGauge f X.2⟩

theorem reduce_comp (f : A →* B) {N P : Model H A} (F : Gauge M N i)
    (E : Gauge N P (MonoidHom.id H)) :
    mapGauge f (F.comp E) = (mapGauge f F).comp (mapGauge f E) := by
  apply Gauge.ext_scalar
  funext a b c
  simp

theorem reduce_rel (f : A →* B) {X Y : Marked i M} (e : Rel X Y) :
    Rel (reduce f X) (reduce f Y) := by
  obtain ⟨E,⟨u⟩⟩ := e
  have h := change_map f u
  rw [reduce_comp] at h
  exact ⟨mapGauge f E,h⟩

variable [Fintype G] [Fintype H] (surj : Function.Surjective f)
  (r : LiftsPowerRoots f (Fintype.card G)) (s : LiftsPowerRoots f (Fintype.card H))

include surj r s in
theorem lift_rel {X Y : Marked i M} (e : Rel (reduce f X) (reduce f Y)) : Rel X Y := by
  obtain ⟨E,⟨u⟩⟩ := e
  obtain ⟨D,hd⟩ := lift_gauge (M := X.1) (N := Y.1) surj s E
  have h : Change (mapGauge f (X.2.comp D)) (mapGauge f Y.2) := by
    rw [reduce_comp,hd]
    exact u
  exact ⟨D,⟨(lift_change surj r h).choose⟩⟩

include surj r s in
theorem lift_marked : Function.Surjective (reduce (i := i) (M := M) f) := by
  rintro ⟨N,F⟩
  obtain ⟨P,rfl⟩ := lift_model surj s N
  obtain ⟨K,rfl⟩ := lift_gauge surj r F
  exact ⟨⟨P,K⟩,rfl⟩

include surj r s in
theorem obstruction_specializes (i : G →* H) (M : Model G A) :
    obstruction i M = 0 ↔ obstruction i (mapModel f M) = 0 := by
  rw [← exists_iff,← exists_iff]
  exact ⟨fun ⟨X⟩ => ⟨reduce f X⟩,fun ⟨Y⟩ => ⟨(lift_marked surj r s Y).choose⟩⟩

/-- Reduction of marked extension classes is a bijection provided prescribed
roots lift uniquely in both relevant orders. -/
def specialize (surj : Function.Surjective f)
    (r : LiftsPowerRoots f (Fintype.card G)) (s : LiftsPowerRoots f (Fintype.card H))
    (i : G →* H) (M : Model G A) :
    Quotient (setoid i M) ≃ Quotient (setoid i (mapModel f M)) := by
  let q : Quotient (setoid i M) → Quotient (setoid i (mapModel f M)) :=
    Quotient.map (reduce f) (fun _ _ h => reduce_rel f h)
  apply Equiv.ofBijective q
  constructor
  · intro X Y
    induction X using Quotient.inductionOn with | _ X =>
      induction Y using Quotient.inductionOn with | _ Y =>
        intro h
        have e : Rel (reduce f X) (reduce f Y) := Quotient.exact h
        exact Quotient.sound (lift_rel surj r s e)
  · intro X
    induction X using Quotient.inductionOn with | _ X =>
      obtain ⟨Y,rfl⟩ := lift_marked surj r s X
      exact ⟨Quotient.mk _ Y,rfl⟩

/-- Over a characteristic-zero field, marked extensions of a fixed
formal neutral model are classified by their constant terms. -/
def formal {k : Type u} [Field k] [CharZero k] (i : G →* H)
    (M : Model G (PowerSeries k)ˣ) :
    Quotient (setoid i M) ≃ Quotient (setoid i (mapModel (residue k) M)) :=
  specialize (surj_residue k) (series_roots (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
    (series_roots (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) i M

end Marked
end CatLib.TwoCategory.Structural.Rigidity
