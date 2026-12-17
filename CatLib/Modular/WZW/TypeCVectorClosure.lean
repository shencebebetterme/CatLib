/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:21:23 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCOrbit
public import CatLib.Modular.WZW.ProductSteps
public import CatLib.Modular.WZW.ColumnGeneration
public import CatLib.Modular.WZW.SurvivingSteps

/-! # Tensor generation by the symplectic vector representation

Any fundamental label is built by adding the positive letters in order.
This construction can start from any weight below the top level of the
alcove. Once the corresponding interior summands split off, every alcove
line is a summand of a tensor power of the vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory MonoidalCategory Limits DynkinType
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory
  Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
  (h : DynkinType.LongestAction (DynkinType.C n hn) k)
local notation "T" => C n hn
local notation "L" => Weight (T) k

local instance (priority := high) vectorQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

def VectorRetracts : Prop :=
  ∀ (a c : L) (j : Bool × Fin n), c.degree = a.degree + step j →
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (exterior hn hk 1).integrableModule))

abbrev vector : h.Survivor := ⟨exterior hn hk 1, h.dimension_nonzero _⟩

/-- Positive letters alone reach all dominant alcove labels from the vacuum. -/
theorem vector_induction {P : L → Prop} (unit : P (Weight.vacuum _ _))
    (add : ∀ (a c : L) (j : Fin n), c.degree = a.degree + step (true,j) → P a → P c)
    (a : L) : P a :=
  column_induction (t := T) (fun _ => rfl) unit add a

local notation "G" => fun _ : Unit => h.survivingLine (vector hn hk h)

theorem vector_generates (r : VectorRetracts hn hk) (a : h.Survivor) :
    ∃ w, Nonempty (Retract (h.survivingLine a) (generatorWord (G) w)) :=
  h.column_generates (vector hn hk h) (fun _ => rfl) (fun x y j => r x y (true,j)) a

theorem survivingClosed_of_vector (r : VectorRetracts hn hk)
    (prod : ∀ a : h.Survivor, simpleSupport h.survivingSupport
      (h.survivingLine a ⊗ h.survivingLine (vector hn hk h))) :
    h.SurvivingClosed := by
  refine simpleSupport.tensor_of_generators h.survivingClasses h.survivingLine
    h.survivingRepIso h.projected_semisimple (G) ?_ (vector_generates hn hk h r)
  exact fun _ a => (simpleSupport h.survivingSupport).prop_of_mono (β_ _ _).hom (prod a)

theorem survivingClosed_of_shifts
    (hz : ∀ (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
      (_ : a.integrableModule ⊗ (exterior hn hk 1).integrableModule ≅
        ⨁ fun i => (f i).closedModule hk) (i : Fin m),
      (T).level (f i).val = k+1 → (T).probeValue k ((f i).closedModule hk) 0 = 0)
    (hr : VectorRetracts hn hk) : h.SurvivingClosed := by
  apply survivingClosed_of_vector hn hk h hr
  intro a
  have le : (T).level a.val.val + (T).level (exterior hn hk 1).val ≤ k+1 :=
    Nat.add_le_add a.val.property (exterior_level hn 1)
  obtain ⟨_,v,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a.val (exterior hn hk 1) le
  exact h.surviving_support_of_decomposition hk a (vector hn hk h) v e (hz a.val v e)

end CatLib.WZW.TypeC
