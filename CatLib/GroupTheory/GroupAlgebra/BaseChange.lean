/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, GroupAlgebra/BaseChange.
-/
module

public import CatLib.GroupTheory.GroupAlgebra.DimensionSeparation

@[expose] public section

open MonoidAlgebra

namespace CatLib.GroupAlgebra

section Functions

variable (K : Type*) [CommRing K] {G : Type*}

/-- The additive extension of a function composed with an additive map. -/
lemma linExt_comp_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (v : G → A) (z : MonoidAlgebra ℤ G) : lin ℤ (fun g => f (v g)) z = f (lin ℤ v z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c => rw [lin_single, lin_single, map_zsmul]

/-- The linear extension of a function composed with a map of groups. -/
lemma lin_comp_mapDomain {H M : Type*} [AddCommGroup M] [Module K M] (f : G → H) (v : H → M)
    (x : MonoidAlgebra K G) : lin K (fun g => v (f g)) x = lin K v (mapDomain f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, mapDomain_add, map_add, hy, hz]
  | single g c => rw [mapDomain_single, lin_single, lin_single]

end Functions

variable (K : Type*) [CommRing K] {G : Type*} [Group G]

/-- The `K`-linear extension of a function with values in a `K`-module, on the image of an
element of the integral group ring, is the additive extension of the function. -/
lemma lin_mapRingHom_intCast {M : Type*} [AddCommGroup M] [Module K M] (v : G → M)
    (z : MonoidAlgebra ℤ G) :
    lin K v (mapRingHom G (Int.castRingHom K) z) = lin ℤ v z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c =>
    rw [mapRingHom_single, lin_single, lin_single, eq_intCast, Int.cast_smul_eq_zsmul]

variable (G)

/-- The `n`-th power of the augmentation ideal of `K[G]` is spanned over `K` by the image of the
`n`-th power of the augmentation ideal of the integral group ring. -/
lemma augPow_le_span_mapRingHom (n : ℕ) :
    augPow K G n ≤
      Submodule.span K (mapRingHom G (Int.castRingHom K) '' (augPow ℤ G n : Set _)) := by
  induction n with
  | zero =>
    intro x _
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add y z hy hz => exact add_mem (hy Submodule.mem_top) (hz Submodule.mem_top)
    | single g c =>
      have h : single g c = c • mapRingHom G (Int.castRingHom K) (single g (1 : ℤ)) := by
        rw [mapRingHom_single, eq_intCast, Int.cast_one, MonoidAlgebra.smul_single, smul_eq_mul,
          mul_one]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.mem_top, rfl⟩)
  | succ n ih =>
    rw [augPow_succ]
    refine (mul_le_mul' (augSub_eq_span K G).le ih).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨(single g (1 : ℤ) - 1) * y,
      mul_mem_augPow_succ (single_sub_one_mem g) hy, ?_⟩
    rw [map_mul, map_sub, map_one, mapRingHom_single, eq_intCast, Int.cast_one]

variable {G}

/-- If the additive extension of an integer-valued function kills the `n`-th power of the
augmentation ideal of the integral group ring, then the `K`-linear extension of the function,
read in `K`, kills the `n`-th power of the augmentation ideal of `K[G]`. -/
theorem lin_intCast_eq_zero {n : ℕ} {v : G → ℤ} (hv : ∀ y ∈ augPow ℤ G n, lin ℤ v y = 0)
    {x : MonoidAlgebra K G} (hx : x ∈ augPow K G n) : lin K (fun g => (v g : K)) x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (augPow_le_span_mapRingHom K G n hx)
  · rintro _ ⟨y, hy, rfl⟩
    rw [lin_mapRingHom_intCast]
    have h := linExt_comp_addMonoidHom (Int.castAddHom K) v y
    simp only [Int.coe_castAddHom] at h
    rw [h, hv y hy, Int.cast_zero]
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

end CatLib.GroupAlgebra
