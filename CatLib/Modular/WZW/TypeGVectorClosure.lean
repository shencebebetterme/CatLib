/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:00:32 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGInduction
public import CatLib.Modular.WZW.ProductSteps
public import CatLib.Modular.WZW.VacuumExtensions

/-! # Tensor closure from the type G₂ vector rule

Starting at the vacuum, two positive short-root steps suffice to
reach the long fundamental label. Closure thus requires only tensor
products with the seven-dimensional representation.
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

namespace TypeG
variable {k : ℕ} (hk : 1 ≤ k)
  (h : DynkinType.LongestAction DynkinType.G₂ k)
local notation "T" => G₂
local notation "L" => Weight (T) k
local notation "V" => vector hk

local instance (priority := high) vectorQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

def VectorRetracts : Prop :=
  ∀ (a c : L) (j : Bool × Fin 3), c.degree = a.degree + step j →
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V).integrableModule))

abbrev label (a : L) : h.Survivor := ⟨a, h.dimension_nonzero _⟩
abbrev line (a : L) := h.survivingLine (label h a)
local notation "S" => simpleSupport h.survivingSupport
local notation "X" => line h

theorem survivingClosed_of_vector (hr : VectorRetracts hk)
    (hv : ∀ a : L, (S) ((X) a ⊗ (X) (V))) :
    h.SurvivingClosed := by
  let Q := fun a b : L => (S) ((X) a ⊗ (X) b)
  have unit (a : L) : Q a (Weight.vacuum _ _) :=
    (S).prop_of_mono (whiskerLeftIso ((X) a) h.survivingVacuumIso ≪≫ ρ_ _).hom
      (h.surviving_mem (label h a))
  have app (x a b : L) (j : Bool × Fin 3) (e : b.degree = a.degree + step j)
      (hx : Q x a) : Q x b := by
    obtain ⟨p⟩ := hr a b j e
    let q := h.survivorRetract (a := label h a) (b := label h (V))
      (c := label h b) p
    apply (S).prop_of_mono (q.map (tensorLeft ((X) x))).i
    apply (S).prop_of_mono (α_ ((X) x) ((X) a) ((X) (V))).inv
    apply (S).prop_of_mono (β_ _ _).hom
    exact simpleSupport.generator_tensor h.survivingClasses h.survivingLine h.survivingRepIso
      h.projected_semisimple (fun _ : Unit => (X) (V))
      (fun _ a => (S).prop_of_mono (β_ _ _).hom (hv a.val)) () hx
  intro a b
  exact vector_induction (P := Q a.val) (app _) (unit _) b.val

theorem survivingClosed_of_shifts
    (hz : ∀ (a : L) {m : ℕ} (f : Fin m → Weight (T) (k+1))
      (_ : a.integrableModule ⊗ (V).integrableModule ≅
        ⨁ fun i => (f i).closedModule hk) (i : Fin m),
      (T).level (f i).val = k+1 → (T).probeValue k ((f i).closedModule hk) 0 = 0)
    (hr : VectorRetracts hk) : h.SurvivingClosed := by
  apply survivingClosed_of_vector hk h hr
  intro a
  have le : (T).level a.val + (T).level (V).val ≤ k+1 :=
    Nat.add_le_add a.property (vector_level hk).le
  obtain ⟨_,v,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (V) le
  exact h.surviving_support_of_decomposition hk (label h a) (label h (V)) v e (hz a v e)

end TypeG
end CatLib.WZW
