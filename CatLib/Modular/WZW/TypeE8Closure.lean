/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:04:15 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8SquareGap

/-! # Generating the E₈ quotient by adjoint steps

Once all adjoint products have alcove support, closure under arbitrary
tensor products reduces to the single preferred step at each nonzero
label. In particular, positive-root retracts suffice.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory MonoidalCategory Limits DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] Abelian.hasFiniteBiproducts LongestAction.projectedTensorCategory
variable {k : ℕ} (hk : 2 ≤ k) (h : E₈.LongestAction k)
local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian
local notation "L" => Weight E₈ k
local notation "V" => adjoint hk

def AdjointRetracts : Prop :=
  ∀ (a c : L) (j : Fin 120), c.degree = a.degree + eps j →
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V).integrableModule))

abbrev label (a : L) : h.Survivor := ⟨a, h.dimension_nonzero _⟩
abbrev line (a : L) := h.survivingLine (label h a)
local notation "S" => simpleSupport h.survivingSupport
local notation "X" => line h

theorem survivingClosed_of_product
    (hr : ∀ (a b : L), b.degree = a.degree + eps (preferred b) →
      Nonempty (Retract b.integrableModule (a.integrableModule ⊗ (V).integrableModule)))
    (hv : ∀ a : L, (S) ((X) a ⊗ (X) (V))) :
    h.SurvivingClosed := by
  let Q := fun a b : L => (S) ((X) a ⊗ (X) b)
  have unit (a : L) : Q a (Weight.vacuum _ _) :=
    (S).prop_of_mono (whiskerLeftIso ((X) a) h.survivingVacuumIso ≪≫ ρ_ _).hom
      (h.surviving_mem (label h a))
  have app (x a b : L) (e : b.degree = a.degree + eps (preferred b))
      (hx : Q x a) : Q x b := by
    obtain ⟨p⟩ := hr a b e
    let q := h.survivorRetract (a := label h a) (b := label h (V))
      (c := label h b) p
    apply (S).prop_of_mono (q.map (tensorLeft ((X) x))).i
    apply (S).prop_of_mono (α_ ((X) x) ((X) a) ((X) (V))).inv
    apply (S).prop_of_mono (β_ _ _).hom
    exact simpleSupport.generator_tensor h.survivingClasses h.survivingLine h.survivingRepIso
      h.projected_semisimple (fun _ : Unit => (X) (V))
      (fun _ a => (S).prop_of_mono (β_ _ _).hom (hv a.val)) () hx
  intro a b
  suffices w : ∀ y : L, Q a.val y from w b.val
  intro y
  induction y using WellFounded.induction (measure size).wf with
  | h y ih =>
    by_cases pos : 0 < E₈.level y.val
    · obtain ⟨c,hc,sm⟩ := label_step y pos
      exact app _ _ _ hc (ih c sm)
    have eq : y = Weight.vacuum E₈ k := by
      apply Subtype.ext
      ext j
      change y.val j = 0
      exact Nat.eq_zero_of_le_zero ((E₈.coord_le_level y.val j).trans (by omega))
    exact eq.symm ▸ unit a.val

variable (hz : ∀ a : Weight E₈ k, Weight.WallSummandsVanish (le_trans (by decide) hk) a (adjoint hk))
    (hd : k = 2 → DiagonalRetracts hk)
include hz hd

theorem survivingClosed_of_preferred
    (hr : ∀ (a b : L), b.degree = a.degree + eps (preferred b) →
      Nonempty (Retract b.integrableModule (a.integrableModule ⊗ (V).integrableModule))) :
    h.SurvivingClosed :=
  survivingClosed_of_product hk h hr (adjoint_product_support hk h hz hd)

theorem survivingClosed (hr : AdjointRetracts hk) : h.SurvivingClosed :=
  survivingClosed_of_preferred hk h hz hd (fun a b => hr a b (preferred b))

end CatLib.WZW.TypeE8
