/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:08:48 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianPairing

/-! # Interchanging the two markings of a Lagrangian extension -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open AbelianThreeCocycle
universe u
variable {k B G : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommGroup B] [Finite B] [CommGroup G] [Finite G]
  (q : PreMetricForm k G) (i : (B →* kˣ) →* G)

def projection : G →* B :=
  let t : quadraticForms G kˣ := ⟨q.q,q.inv,q.polar_mul⟩
  (CommGroup.monoidHomMonoidHomEquiv B k).toMonoidHom.comp
    (MonoidHom.mk' (fun x => (bilinear t x).comp i)
      (fun x y => MonoidHom.ext fun χ => by simp))

theorem projection_value (x : G) (χ : B →* kˣ) :
    χ (projection q i x) = polarization q.q (i χ) x := by
  refine (CommGroup.apply_monoidHomMonoidHomEquiv k χ
    ((bilinear (⟨q.q,q.inv,q.polar_mul⟩ : quadraticForms G kˣ) x).comp i)).trans ?_
  change polarization q.q x (i χ) = _
  simp only [polarization,mul_comm]

variable (m : q.IsMetric) (inj : Function.Injective i)
  (iso : ∀ χ, q.q (i χ) = 1) (sz : Nat.card G = Nat.card B ^ 2)

include m inj in
theorem projection_surjective : Function.Surjective (projection q i) := by
  intro b
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff k (projection q i).range b).mp
  intro χ h
  have e : i χ = 1 := m _ fun x => by
    rw [← projection_value]
    exact h _ ⟨x,rfl⟩
  rw [show χ = 1 from inj (e.trans i.map_one.symm),MonoidHom.one_apply]

include m inj iso sz in
theorem projection_ker : i.range = (projection q i).ker := by
  have le : i.range ≤ (projection q i).ker := by
    rintro _ ⟨χ,rfl⟩
    apply (CommGroup.forall_apply_eq_apply_iff B (M := k)).mp
    intro ψ
    rw [projection_value,polarization,← map_mul,iso,iso,iso,map_one,one_mul,div_one]
  apply Subgroup.eq_of_le_of_card_ge le
  have a := Subgroup.card_ker_mul_card_of_surjective (projection_surjective q i m inj)
  rw [sz,pow_two] at a
  rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos a,
    ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

def fromMark (m : q.IsMetric) (inj : Function.Injective i) (iso : ∀ χ, q.q (i χ) = 1)
    (sz : Nat.card G = Nat.card B ^ 2) : LagrangianExtension k B where
  E := G
  form := q
  metric := m
  p := projection q i
  surjective := projection_surjective q i m inj
  isotropic := by
    rw [← projection_ker q i m inj iso sz]
    rintro _ ⟨χ,rfl⟩
    exact iso χ
  size := sz

theorem fromMark_mark (χ : B →* kˣ) : (fromMark q i m inj iso sz).mark χ = i χ := by
  let X := fromMark q i m inj iso sz
  apply div_eq_one.mp
  apply m
  intro x
  have a : polarization q.q (X.mark χ) x = polarization q.q (i χ) x :=
    (X.mark_value χ x).trans (projection_value q i x χ)
  let t : quadraticForms G kˣ := ⟨q.q,q.inv,q.polar_mul⟩
  change bilinear t ((show G from X.mark χ) / i χ) x = 1
  rw [map_div,MonoidHom.div_apply,div_eq_one]
  exact a

theorem equivalent_iff_marks (X Y : LagrangianExtension k B) :
    X.Equivalent Y ↔ ∃ e : X.E ≃* Y.E, (∀ x, Y.form.q (e x) = X.form.q x) ∧
      ∀ χ, e (X.mark χ) = Y.mark χ := by
  have pair (e : X.E ≃* Y.E) (h : ∀ x, Y.form.q (e x) = X.form.q x)
      (χ : B →* kˣ) (x : X.E) :
      polarization Y.form.q (e (X.mark χ)) (e x) = χ (X.p x) := by
    rw [← X.mark_value,polarization,polarization,← map_mul,h,h,h]
  constructor
  · rintro ⟨e,p,h⟩
    refine ⟨e,h,fun χ => div_eq_one.mp (Y.metric _ fun y => ?_)⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    let t : quadraticForms Y.E kˣ := ⟨Y.form.q,Y.form.inv,Y.form.polar_mul⟩
    change bilinear t _ (e x) = 1
    rw [map_div,MonoidHom.div_apply,div_eq_one]
    exact (pair e h χ x).trans (by rw [← p]; exact (Y.mark_value χ _).symm)
  · rintro ⟨e,h,p⟩
    refine ⟨e,fun x => (CommGroup.forall_apply_eq_apply_iff B (M := k)).mp fun χ => ?_,h⟩
    rw [← Y.mark_value,← p,pair e h]

end CatLib.LagrangianExtension
