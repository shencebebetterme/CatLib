/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:30:17 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.StabilizerBasis

/-! EGNO 7.12.20. The grading group need not be finite for the basis argument. -/

open CategoryTheory Limits CatLib CatLib.FiniteGroupRepresentations

example (k G : Type*) [Field k] [Group G] {M : Type*} [Category* M] [Preadditive M]
    [Linear k M] (U : M) (d : G → Submodule k (U ⟶ U))
    (id_mem : 𝟙 U ∈ d 1)
    (mul_mem : ∀ g h (f f' : U ⟶ U), f ∈ d g → f' ∈ d h → f ≫ f' ∈ d (g * h))
    (iso : ∀ g (f : U ⟶ U), f ∈ d g → f ≠ 0 → IsIso f)
    (scalar : ∀ f ∈ d 1, ∃ a : k, f = a • 𝟙 U)
    (ind : iSupIndep d) (spans : ⨆ g, d g = ⊤) (nz : ¬ IsZero U) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (t : Module.Basis H k (U ⟶ U)),
      IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ ∧
      (∀ g, ψ 1 g = 1 ∧ ψ g 1 = 1) ∧ (∀ g : H, t g ∈ d g.val) ∧
      t 1 = 𝟙 U ∧ ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h) := by
  obtain ⟨H, ψ, t, hψ, one, deg, unit, mul⟩ :=
    exists_stabilizer_basis k G U d id_mem mul_mem iso scalar ind spans nz
  refine ⟨H, ψ, t, hψ, ?_, deg, unit, mul⟩
  intro g
  constructor
  · simpa [one] using hψ.left_unit g
  · simpa [one] using hψ.right_unit g

#print axioms CatLib.FiniteGroupRepresentations.inv_mem_of_homogeneous
#print axioms CatLib.FiniteGroupRepresentations.proportional_of_homogeneous
#print axioms CatLib.FiniteGroupRepresentations.exists_stabilizer_basis
