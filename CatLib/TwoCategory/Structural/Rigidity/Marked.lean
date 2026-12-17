/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:29:13 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Extension

/-! # Finiteness with a marked neutral inclusion

An extension can retain a chosen comparison identifying its neutral
restriction with the input model. An ambient equivalence must then
match the two inclusions up to a compatible tensorator modification.
There are finitely many classes even with this finer equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

universe u
variable {G H A : Type u} [Group G] [Group H] [CommGroup A]

/-- An ambient twist and a specified monoidal lift of the fixed degree map. -/
abbrev Marked (i : G →* H) (M : Model G A) := Σ N : Model H A, Gauge M N i

namespace Marked
variable {i : G →* H} {M : Model G A} {N P L : Model H A}

/-- Compare the chosen inclusions by a monoidal biequivalence of ambient twists
and a unital modification over the fixed grading homomorphism. -/
def Rel (X Y : Marked i M) : Prop :=
  ∃ E : Gauge X.1 Y.1 (MonoidHom.id H), Nonempty (Change (X.2.comp E) Y.2)

theorem post {F K : Gauge M N i} (h : Nonempty (Change F K))
    (E : Gauge N P (MonoidHom.id H)) :
    Nonempty (Change (F.comp E) (K.comp E)) := by
  obtain ⟨j,hj⟩ := (change_iff F K).mp h
  apply (change_iff _ _).mpr
  refine ⟨j,fun a b c => ?_⟩
  rw [Gauge.comp_scalar,Gauge.comp_scalar,hj]
  ac_rfl

theorem right_id (F : Gauge M N i) :
    (F.comp (Gauge.identity N) : Gauge M N i) = F := by
  apply Gauge.ext_scalar
  funext a b c
  exact mul_one _

theorem assoc (F : Gauge M N i) (E : Gauge N P (MonoidHom.id H))
    (D : Gauge P L (MonoidHom.id H)) :
    ((F.comp E).comp D : Gauge M L i) = F.comp (E.comp D) := by
  apply Gauge.ext_scalar
  funext a b c
  exact mul_assoc _ _ _

theorem cancel (F : Gauge M N i) (E : Gauge N P (MonoidHom.id H)) :
    ((F.comp E).comp (Gauge.inverse (e := MulEquiv.refl H) E) : Gauge M N i) = F := by
  apply Gauge.ext_scalar
  funext a b c
  exact mul_inv_cancel_right _ _

theorem rel_of_change {F K : Gauge M N i} (h : Nonempty (Change F K)) :
    Rel (i := i) (M := M) ⟨N,F⟩ ⟨N,K⟩ := by
  refine ⟨Gauge.identity N,?_⟩
  change Nonempty (Change (F.comp (Gauge.identity N) : Gauge M N i) K)
  rw [right_id]
  exact h

theorem rel_symm {X Y : Marked i M} (h : Rel X Y) : Rel Y X := by
  obtain ⟨E,e⟩ := h
  let D : Gauge Y.1 X.1 (MonoidHom.id H) := Gauge.inverse (e := MulEquiv.refl H) E
  refine ⟨D,(changeSetoid M X.1 i).symm ?_⟩
  have d := post e D
  change Nonempty (Change ((X.2.comp E).comp
    (Gauge.inverse (e := MulEquiv.refl H) E) : Gauge M X.1 i) (Y.2.comp D)) at d
  rw [cancel] at d
  exact d

theorem rel_trans {X Y Z : Marked i M} (h : Rel X Y) (k : Rel Y Z) : Rel X Z := by
  obtain ⟨E,e⟩ := h
  obtain ⟨D,d⟩ := k
  refine ⟨E.comp D,(changeSetoid M Z.1 i).trans ?_ d⟩
  have w := post e D
  change Nonempty (Change ((X.2.comp E).comp D : Gauge M Z.1 i) (Y.2.comp D)) at w
  rw [assoc] at w
  exact w

def setoid (i : G →* H) (M : Model G A) : Setoid (Marked i M) where
  r := Rel
  iseqv := {
    refl := fun X => rel_of_change ((changeSetoid M X.1 i).refl X.2)
    symm := rel_symm
    trans := rel_trans }

/-- The cokernel obstruction still detects existence with the comparison retained. -/
theorem exists_iff (i : G →* H) (M : Model G A) :
    Nonempty (Marked i M) ↔ obstruction i M = 0 := by
  rw [obstruction_zero_iff]
  exact ⟨fun ⟨⟨N,F⟩⟩ => ⟨N,⟨F⟩⟩,fun ⟨N,⟨F⟩⟩ => ⟨⟨N,F⟩⟩⟩

/-- A parametrization, retaining all choices of the inclusion modulo change. -/
abbrev Parameters (i : G →* H) (M : Model G A) :=
  Σ r : Quotient (gaugeSetoid H A), Quotient (changeSetoid M r.out i)

def assemble (p : Parameters i M) : Quotient (setoid i M) :=
  Quotient.lift (s := changeSetoid M p.1.out i) (fun F => Quotient.mk (setoid i M) ⟨_,F⟩)
    (fun _ _ h => Quotient.sound (rel_of_change h)) p.2

theorem assemble_surjective (i : G →* H) (M : Model G A) :
    Function.Surjective (assemble (i := i) (M := M)) := by
  intro x
  induction x using Quotient.inductionOn with | _ X =>
    let r := Quotient.mk (gaugeSetoid H A) X.1
    have he : Nonempty (Gauge X.1 r.out (MonoidHom.id H)) :=
      Quotient.exact (Quotient.out_eq r).symm
    obtain ⟨E⟩ := he
    let F : Gauge M r.out i := X.2.comp E
    refine ⟨⟨r,Quotient.mk _ F⟩,Eq.symm (Quotient.sound ?_)⟩
    exact ⟨E,(changeSetoid M r.out i).refl F⟩

/-- Finitely many extensions even when the neutral identification is
remembered up to a compatible unital tensorator modification. -/
theorem finite_marked {k : Type u} [Field k] [IsAlgClosed k] [Finite G] [Finite H]
    (i : G →* H) (M : Model G kˣ) : Finite (Quotient (setoid i M)) := by
  let := finite_four_cohomology H k
  let : Finite (Quotient (gaugeSetoid H kˣ)) := Finite.of_equiv _ (gaugeClasses H kˣ).symm
  let : ∀ r : Quotient (gaugeSetoid H kˣ), Finite (Quotient (changeSetoid M r.out i)) :=
    fun r => finite_lifts i M r.out
  exact Finite.of_surjective _ (assemble_surjective i M)

/-- Count the ambient classes by fourth cohomology and the marking choices by
third cohomology. The inequality accounts for empty fibres and automorphisms. -/
theorem card_marked_le {k : Type u} [Field k] [IsAlgClosed k] [Finite G] [Finite H]
    (i : G →* H) (M : Model G kˣ) :
    Nat.card (Quotient (setoid i M)) ≤
      Nat.card (Fourth H kˣ) * Nat.card (groupCohomology (trivialAssociatorCoefficients G kˣ) 3) := by
  let := finite_four_cohomology H k
  let := finite_associator_cohomology G k
  let := finite_marked i M
  let := Finite.of_equiv _ (gaugeClasses H kˣ).symm
  let := Fintype.ofFinite (Quotient (gaugeSetoid H kˣ))
  let : ∀ r : Quotient (gaugeSetoid H kˣ), Finite (Quotient (changeSetoid M r.out i)) :=
    fun r => finite_lifts i M r.out
  refine (Nat.card_le_card_of_surjective _ (assemble_surjective i M)).trans ?_
  unfold Parameters
  rw [Nat.card_sigma,← Nat.card_congr (gaugeClasses H kˣ),Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (g := fun _ => Nat.card
    (groupCohomology (trivialAssociatorCoefficients G kˣ) 3)) ?_).trans ?_
  · intro r _
    cases isEmpty_or_nonempty (Gauge M r.out i) with
    | inl h => simp
    | inr h => exact (Nat.card_congr (liftClasses h.some)).le
  · simp

end Marked
end CatLib.TwoCategory.Structural.Rigidity
