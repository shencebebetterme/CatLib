/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:47:42 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Induction
public import CatLib.Modular.WZW.ProductSteps
public import CatLib.Modular.WZW.VacuumExtensions

/-! # Tensor closure from the type E₆ vector rule

Every alcove label is reached by minuscule steps from the vacuum.
It therefore suffices to check the two products with a minuscule
factor on the right.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits DynkinType
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory
  Abelian.hasFiniteBiproducts

namespace TypeE6
variable {k : ℕ} (hk : 1 ≤ k)
  (h : DynkinType.LongestAction DynkinType.E₆ k)
local notation "T" => E₆
local notation "L" => Weight (T) k

local instance (priority := high) vectorQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

def VectorRetracts : Prop :=
  ∀ (a c : L) (j : Bool × Fin 27), c.degree = a.degree + step j →
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (vector hk j.1).integrableModule))

abbrev label (a : L) : h.Survivor := ⟨a, h.dimension_nonzero _⟩
abbrev line (a : L) := h.survivingLine (label h a)
local notation "S" => simpleSupport h.survivingSupport
local notation "X" => line h

theorem survivingClosed_of_vector (hr : VectorRetracts hk)
    (hv : ∀ (s : Bool) (a : L), (S) ((X) a ⊗ (X) (vector hk s))) :
    h.SurvivingClosed := by
  let Q := fun a b : L => (S) ((X) a ⊗ (X) b)
  have unit (a : L) : Q a (Weight.vacuum _ _) :=
    (S).prop_of_mono (whiskerLeftIso ((X) a) h.survivingVacuumIso ≪≫ ρ_ _).hom
      (h.surviving_mem (label h a))
  have app (x a b : L) (j : Bool × Fin 27) (e : b.degree = a.degree + step j)
      (hx : Q x a) : Q x b := by
    obtain ⟨p⟩ := hr a b j e
    let q := h.survivorRetract (a := label h a) (b := label h (vector hk j.1))
      (c := label h b) p
    apply (S).prop_of_mono (q.map (tensorLeft ((X) x))).i
    apply (S).prop_of_mono (α_ ((X) x) ((X) a) ((X) (vector hk j.1))).inv
    apply (S).prop_of_mono (β_ _ _).hom
    exact simpleSupport.generator_tensor h.survivingClasses h.survivingLine h.survivingRepIso
      h.projected_semisimple (fun s : Bool => (X) (vector hk s))
      (fun s a => (S).prop_of_mono (β_ _ _).hom (hv s a.val)) j.1 hx
  intro a b
  exact vector_induction (P := Q a.val) (app _) (unit _) b.val

theorem survivingClosed_of_shifts
    (hz : ∀ (s : Bool) (a : L) {m : ℕ} (f : Fin m → Weight (T) (k+1))
      (_ : a.integrableModule ⊗ (vector hk s).integrableModule ≅
        ⨁ fun i => (f i).closedModule hk) (i : Fin m),
      (T).level (f i).val = k+1 → (T).probeValue k ((f i).closedModule hk) 0 = 0)
    (hr : VectorRetracts hk) : h.SurvivingClosed := by
  apply survivingClosed_of_vector hk h hr
  intro s a
  have le : (T).level a.val + (T).level (vector hk s).val ≤ k+1 :=
    Nat.add_le_add a.property (vector_level hk s).le
  obtain ⟨_,v,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (vector hk s) le
  exact h.surviving_support_of_decomposition hk (label h a) (label h (vector hk s)) v e (hz s a v e)

end TypeE6
end CatLib.WZW
