/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:10:16 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.IndecomposableCategorifications

/-! # Finiteness of indecomposable multifusion categories with bounded fusion rules

The diagonal fusion categories inherit both bounds from the ambient family.
A column has at most as many simples as the ambient category. The resulting
finite list of module categories controls the possible Morita duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Limits
attribute [local instance] blockFusion
set_option backward.isDefEq.respectTransparency false
universe u w
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {J : Type w} (C : J → Type u) [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)]

/-- Simultaneous bounds on rank and all structure constants imply finiteness
up to linear tensor equivalence for indecomposable multifusion categories. -/
theorem finite_indecomposable_of_bounds (hc : ∀ j, IsIndecomposableMultitensorCategory (C j))
    {r B : ℕ} (hr : ∀ j, Nat.card (SimpleClass (C j)) ≤ r)
    (hb : ∀ j, ∀ a b t : SimpleClass (C j), fusionMultiplicity k a.rep b.rep t.rep ≤ B) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  classical
  let z (j : J) : Bool := decide (IsZero (𝟙_ (C j)))
  apply finite_representatives_of_finite_range z (Set.toFinite _)
  intro a _
  let S := {j : J // z j = a}
  by_cases hz : a = true
  · have zero (j : S) (X : C j.val) : IsZero X := by
      have unit : IsZero (𝟙_ (C j.val)) := of_decide_eq_true (j.property.trans hz)
      exact ((tensorRight X).map_isZero unit).of_iso (λ_ X).symm
    apply finite_representatives_of_finite_cover (A := Unit) (fun _ _ => True)
    · exact fun _ => ⟨(), trivial⟩
    · exact fun _ i j _ _ => tensorEquivalence_of_all_isZero (k := k) (C := fun x : S => C x.val)
        i j (zero i) (zero j)
  · have summand (j : S) : ∃ U : C j.val, Simple U ∧ Nonempty (Retract U (𝟙_ (C j.val))) := by
      have unit : ¬ IsZero (𝟙_ (C j.val)) := fun h => hz (j.property.symm.trans (decide_eq_true h))
      obtain ⟨U, simple, f, mono⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono unit
      let : Projective U := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) U
      let : Injective U := injective_of_projective U
      exact ⟨U, simple, ⟨⟨f, Injective.factorThru (𝟙 U) f, Injective.comp_factorThru ..⟩⟩⟩
    choose U simple retract using summand
    let v (j : S) := (retract j).some
    apply finite_indecomposable_of_corners (fun j : S => hc j.val) v (fun j => hr j.val)
    apply finite_tensor_family_of_bounded_rank_and_multiplicity k (fun j : S => Block (v j) (v j))
      (r := r) (B := B)
    · intro j
      let := FiniteAbelianCategory.finite_simples (k := k) (C := C j.val)
      exact (Nat.card_le_card_of_injective _ (diagonalLabels k (v j)).injective).trans (hr j.val)
    · intro j a b t
      rw [diagonalMultiplicity]
      apply hb

end CatLib.BlockMorita
