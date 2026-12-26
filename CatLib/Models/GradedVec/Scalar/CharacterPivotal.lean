/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Pivotal structures of graded vector spaces twisted by a character of the group.
-/
public import CatLib.Models.GradedVec.Scalar.Pivotal.Laws

@[expose] public section
/-! # The pivotal structures of `Vec_G^ω` twisted by a character -/

universe u v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The automorphism of an object of `Vec_G^ω` given by a character `χ` of `G`: the basis
vector `i` is multiplied by the value of `χ` at the degree of `i`. -/
def characterAut (χ : G →* kˣ) (X : VecG k ω) : X ≅ X :=
  monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X) fun i => χ (X.deg i)

/-- The automorphisms of a character commute with every morphism: a morphism has no entry
between basis vectors of different degrees. -/
theorem characterAut_hom_naturality (χ : G →* kˣ) {X Y : VecG k ω} (f : X ⟶ Y) :
    f ≫ (characterAut χ Y).hom = (characterAut χ X).hom ≫ f := by
  refine hom_ext fun i j => ?_
  rw [characterAut, characterAut, monoIso_hom, monoIso_hom, mat_comp_mono, mat_mono_comp,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply, mul_comm]
  by_cases h : X.deg i = Y.deg j
  · rw [h]
  · rw [mat_eq_zero f h, mul_zero, mul_zero]

/-- The automorphism of a character on a tensor product is the tensor product of the
automorphisms: a character is multiplicative. -/
theorem characterAut_hom_tensor (χ : G →* kˣ) (X Y : VecG k ω) :
    (characterAut χ (X ⊗ Y)).hom = (characterAut χ X).hom ⊗ₘ (characterAut χ Y).hom := by
  rw [characterAut, characterAut, characterAut, monoIso_hom, monoIso_hom, monoIso_hom,
    tensorHom_mono]
  refine mono_congr (fun _ => rfl) fun p => ?_
  change ((χ (X.deg p.1 * Y.deg p.2) : kˣ) : k) = (χ (X.deg p.1) : k) * (χ (Y.deg p.2) : k)
  rw [map_mul, Units.val_mul]

end VecG

end CatLib.TensorCategory
