/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:04:23 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SchurComparison
public import CatLib.CategoryTheory.Semisimple.PieriRecursion
public import CatLib.Models.SlTwo.Fusion
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! # The type A₁ tensor rule from the fundamental product

Only the right tensor product with the fundamental object is needed.
Associativity commutes this functor past every left tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory CategoryTheory.Semisimple MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {K C : Type*} [Field K] [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] {ℓ : ℕ}

/-- A Schur family with fundamental tensor graph A_(ℓ+1). -/
structure Pieri (d : SchurGenerators K (Weight ℓ) C) (V : C) (pos : 0 < ℓ) : Prop where
  zero : Nonempty (d.obj 0 ≅ 𝟙_ C)
  one : Nonempty (d.obj ⟨1,by omega⟩ ≅ V)
  step : ∀ c b : Weight ℓ, Module.finrank K (d.obj c ⟶ d.obj b ⊗ V) =
    if c.val = b.val + 1 ∨ c.val + 1 = b.val then 1 else 0

namespace Pieri
variable {d : SchurGenerators K (Weight ℓ) C} {V : C} {pos : 0 < ℓ} (r : Pieri d V pos)
include r

/-- The complete list of multiplicities. -/
theorem multiplicity (a b c : Weight ℓ) :
    Module.finrank K (d.obj c ⟶ d.obj a ⊗ d.obj b) = fusion ℓ a b c := by
  let X : ℕ → C := fun i => if h : i ≤ ℓ then d.obj ⟨i,by omega⟩ else d.obj 0
  have e : (fun i : Weight ℓ => X i) = d.obj := by
    funext i
    simp only [X,dite_eq_left (show i.val ≤ ℓ by omega)]
  have ev (i : Weight ℓ) : X i = d.obj i := congrFun e i
  have o : HomOrthogonal (fun i : Weight ℓ => X i) := by rw [e]; exact d.homOrthogonal
  have hs : ∀ (i : Weight ℓ) (f : X i ⟶ X i), ∃ t : K, f = t • 𝟙 (X i) := by
    intro i
    rw [ev]
    exact d.scalar_end i
  have h0 : ∀ i : Weight ℓ, 𝟙 (X i) ≠ 0 := by
    intro i
    rw [ev]
    exact d.generator_id_ne_zero i
  have hdec : ∀ Z, Nonempty (Decomposition (fun i : Weight ℓ => X i) Z) := by
    rw [e]
    exact d.decomposed
  have t := finrank_hom_of_pieri ℓ X o hs h0 hdec (tensorRight V) (tensorLeft (d.obj a))
    a.val (by omega) (by
      change Nonempty (d.obj a ⊗ X (0 : Weight ℓ).val ≅ X a)
      rw [ev,ev]
      exact ⟨whiskerLeftIso _ r.zero.some ≪≫ ρ_ _⟩)
    (by
      change Nonempty (d.obj a ⊗ X (⟨1,by omega⟩ : Weight ℓ).val ≅ X a ⊗ V)
      rw [ev,ev]
      exact ⟨whiskerLeftIso _ r.one.some⟩)
    (fun j _ => ⟨(α_ _ _ _).symm⟩) (by
      intro i j hi hj
      let c' : Weight ℓ := ⟨i,by omega⟩
      let b' : Weight ℓ := ⟨j,by omega⟩
      change Module.finrank K (X c' ⟶ X b' ⊗ V) = _
      rw [ev,ev]
      exact r.step c' b') b.val c.val (by omega) (by omega)
  rw [ev,ev] at t
  refine t.trans ?_
  simp only [fusion, fusionCoeff, Nat.even_iff]
  split_ifs <;> omega

/-- The tensor product itself is the indicated biproduct, without repetitions. -/
theorem decomposition (a b : Weight ℓ) :
    ∃ B : Bicone (fun c : {c : Weight ℓ // fusion ℓ a b c = 1} => d.obj c.val),
      B.pt = d.obj a ⊗ d.obj b ∧ Nonempty B.IsBilimit := by
  apply (d.decomposed _).some.exists_bicone_of_finrank d.homOrthogonal d.scalar_end d.generator_id_ne_zero
  intro i
  exact (r.multiplicity a b i).trans (fusion_eq_ite ℓ a b i)

end Pieri
end CatLib.SlTwo
