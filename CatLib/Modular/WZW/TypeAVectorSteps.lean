/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:10:29 +08:00
-/
module

public import CatLib.Modular.WZW.TypeASubsets
public import CatLib.Modular.WZW.ColumnGeneration
public import CatLib.Modular.WZW.SurvivingSteps

/-! # Tensor generation by the vector representation of type A

The first `n` vector letters add boxes to columns. When these interior
steps split, induction through partial columns gives every alcove label.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

section Words
variable {C : Type*} [Category* C] [MonoidalCategory C] {J : Type*} (G : J → C)

theorem generatorWord_append_singleton (u : List J) (j : J) :
    generatorWord G (u ++ [j]) = generatorWord G u ⊗ G j := by
  rw [generatorWord, List.foldl_append]
  rfl

/-- Concatenation of words represents the tensor product, with its associators. -/
def generatorWordAppend (u v : List J) :
    generatorWord G u ⊗ generatorWord G v ≅ generatorWord G (u ++ v) := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    exact ρ_ _
  | append_singleton v j ih =>
    rw [← List.append_assoc, generatorWord_append_singleton, generatorWord_append_singleton]
    exact (α_ _ _ _).symm ≪≫ whiskerRightIso ih _

theorem retract_word_tensor {X Y : C} {u v : List J}
    (x : Retract X (generatorWord G u)) (y : Retract Y (generatorWord G v)) :
    Nonempty (Retract (X ⊗ Y) (generatorWord G (u ++ v))) :=
  ⟨(x.map (tensorRight Y)).trans ((y.map (tensorLeft (generatorWord G u))).trans
    (Retract.ofIso (generatorWordAppend G u v)))⟩

end Words

namespace WZW.TypeA
open DynkinType
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
variable (h : DynkinType.LongestAction (DynkinType.A n hn) k)
local notation "L" => Weight (T) k

local instance (priority := high) vectorQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

/-- A one-box addition that remains in the alcove is a summand of the vector product. -/
def VectorRetracts : Prop :=
  ∀ (a c : L) (j : Fin (n+1)), c.degree = a.degree + eps j →
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (exterior hn hk 1).integrableModule))

abbrev vector : h.Survivor := ⟨exterior hn hk 1, h.dimension_nonzero _⟩

abbrev exteriorLine (r : ℕ) :=
  h.survivingLine ⟨exterior hn hk r, h.dimension_nonzero _⟩

theorem exterior_succ_degree {r : ℕ} (hr : r < n+1) :
    (exterior hn hk (r+1)).degree = (exterior hn hk r).degree + eps ⟨r,hr⟩ := by
  ext i
  change (exteriorLabel (r+1) i : ℤ) = (exteriorLabel r i : ℤ) + eps ⟨r,hr⟩ i
  simp only [eps, exteriorLabel, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

local notation "G" => fun _ : Unit => h.survivingLine (vector hn hk h)
variable (r : VectorRetracts hn hk)
include r

omit r in
theorem eps_castSucc (i : Fin n) : eps i.castSucc = columnStep i := by
  funext j
  simp [eps, columnStep, Fin.ext_iff]

theorem vector_generates (a : h.Survivor) :
    ∃ w, Nonempty (Retract (h.survivingLine a) (generatorWord (G) w)) := by
  refine h.column_generates (vector hn hk h) (fun _ => rfl) ?_ a
  intro x y i e
  exact r x y i.castSucc (by rw [eps_castSucc]; exact e)

/-- In particular each fundamental object occurs in a tensor power of the vector. -/
theorem exterior_word (m : ℕ) (_hm : m ≤ n) :
    ∃ w, Nonempty (Retract (exteriorLine hn hk h m) (generatorWord (G) w)) :=
  vector_generates hn hk h r ⟨exterior hn hk m,h.dimension_nonzero _⟩

/-- All tensor products are controlled by products with the vector line. -/
theorem survivingClosed_of_vector
    (step : ∀ a : h.Survivor, simpleSupport h.survivingSupport
      (h.survivingLine a ⊗ h.survivingLine (vector hn hk h))) :
    h.SurvivingClosed := by
  refine simpleSupport.tensor_of_generators h.survivingClasses h.survivingLine
    h.survivingRepIso h.projected_semisimple (G) ?_ (vector_generates hn hk h r)
  exact fun _ a => (simpleSupport h.survivingSupport).prop_of_mono (β_ _ _).hom (step a)

end WZW.TypeA
end CatLib
