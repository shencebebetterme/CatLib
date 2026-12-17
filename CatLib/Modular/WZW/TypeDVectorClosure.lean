/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:34:54 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDInduction
public import CatLib.Modular.WZW.ProductSteps
public import CatLib.Modular.WZW.FirstWallSteps
public import CatLib.Modular.WZW.VacuumExtensions

/-! # Tensor closure from the type D vector rule

Every label grows from the vacuum or a spin label by signed vector
steps. To check products it therefore suffices to check the vector rule
and products of pairs of spin labels. The latter are in the semisimple
range for every level at least two.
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

theorem DynkinType.LongestAction.survivingClosed_one_of_firstWall {t : DynkinType}
    (h : t.LongestAction 1) (hz : t.FirstWallVanishing 1 le_rfl) : h.SurvivingClosed := by
  intro a b
  exact h.surviving_support_through_wall le_rfl hz a b (Nat.add_le_add a.val.property b.val.property)

namespace TypeD
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
  (h : DynkinType.LongestAction (DynkinType.D n hn) k)
local notation "T" => D n hn
local notation "L" => Weight (T) k
local notation "V" => vector hn hk

local instance (priority := high) vectorQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

def VectorRetracts : Prop :=
  ∀ (a c : L) (j : Bool × Fin n), c.degree = a.degree + step j →
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V).integrableModule))

abbrev label (a : L) : h.Survivor := ⟨a, h.dimension_nonzero _⟩
abbrev line (a : L) := h.survivingLine (label hn h a)
local notation "S" => simpleSupport h.survivingSupport
local notation "X" => line hn h

theorem survivingClosed_of_vector (hr : VectorRetracts hn hk)
    (hv : ∀ a : L, (S) ((X) a ⊗ (X) (V)))
    (hs : ∀ s t, (S) ((X) (spin hn hk s) ⊗ (X) (spin hn hk t))) :
    h.SurvivingClosed := by
  let Q := fun a b : L => (S) ((X) a ⊗ (X) b)
  have unit (a : L) : Q a (Weight.vacuum _ _) :=
    (S).prop_of_mono (whiskerLeftIso ((X) a) h.survivingVacuumIso ≪≫ ρ_ _).hom
      (h.surviving_mem (label hn h a))
  have app (x a b : L) (j : Bool × Fin n) (e : b.degree = a.degree + step j)
      (hx : Q x a) : Q x b := by
    obtain ⟨p⟩ := hr a b j e
    let q := h.survivorRetract (a := label hn h a) (b := label hn h (V))
      (c := label hn h b) p
    apply (S).prop_of_mono (q.map (tensorLeft ((X) x))).i
    apply (S).prop_of_mono (α_ ((X) x) ((X) a) ((X) (V))).inv
    apply (S).prop_of_mono (β_ _ _).hom
    exact simpleSupport.generator_tensor h.survivingClasses h.survivingLine h.survivingRepIso
      h.projected_semisimple (fun _ : Unit => (X) (V))
      (fun _ a => (S).prop_of_mono (β_ _ _).hom (hv a.val)) () hx
  have spin_mul (s : Bool) (b : L) : Q (spin hn hk s) b :=
    vector_induction hn hk (P := Q (spin hn hk s)) (app _) (unit _) (hs s) b
  intro a b
  refine vector_induction hn hk (P := Q a.val) (app _) (unit _) ?_ b.val
  exact fun s => (S).prop_of_mono (β_ _ _).hom (spin_mul s a.val)

theorem survivingClosed_of_shifts (hk₂ : 2 ≤ k)
    (hz : ∀ (a : L) {m : ℕ} (f : Fin m → Weight (T) (k+1))
      (_ : a.integrableModule ⊗ (V).integrableModule ≅
        ⨁ fun i => (f i).closedModule hk) (i : Fin m),
      (T).level (f i).val = k+1 → (T).probeValue k ((f i).closedModule hk) 0 = 0)
    (hr : VectorRetracts hn hk) : h.SurvivingClosed := by
  apply survivingClosed_of_vector hn hk h hr
  · intro a
    have le : (T).level a.val + (T).level (V).val ≤ k+1 :=
      Nat.add_le_add a.property (vector_level hn hk).le
    obtain ⟨_,v,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (V) le
    exact h.surviving_support_of_decomposition hk (label hn h a) (label hn h (V)) v e (hz a v e)
  · intro s t
    exact h.surviving_bounded_support (label hn h (spin hn hk s)) (label hn h (spin hn hk t))
      (by simp only [spin_level]; exact hk₂)

end TypeD
end CatLib.WZW
