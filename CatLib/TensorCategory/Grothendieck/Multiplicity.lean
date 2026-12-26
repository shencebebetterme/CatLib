/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Additive maps on the Grothendieck ring: a function on objects that is additive on short exact
sequences, also after tensoring with objects on both sides, descends to the Grothendieck ring.
In a semisimple multitensor category this applies to the dimensions of the spaces of morphisms
from a fixed object.
-/
public import CatLib.CategoryTheory.Monoidal.GrothendieckAdditive
public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.TensorCategory.Existence
public import CatLib.CategoryTheory.Monoidal.GrothendieckFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section
open CatLib
namespace CatLib
open TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace GrothendieckRing

section Multiplicity

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsMultitensor k C] [HasSimpleBiproducts C]

/-- In a semisimple multitensor category the dimension of the space of morphisms from a fixed
object `Z` is additive on the Grothendieck ring: there is an additive map on the Grothendieck
ring with the value `dim Hom(Z, Y)` on the class of every object `Y`. -/
theorem exists_addMonoidHom_finrank_hom (Z : C) :
    ∃ m : GrothendieckRing C →+ ℤ, ∀ Y : C, m (of Y) = (Module.finrank k (Z ⟶ Y) : ℤ) := by
  let := AdmitsLocallyFinite.toAbelian k C
  have : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive k
  obtain ⟨_⟩ := AdmitsMultitensor.hasDuals (k := k) (C := C)
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := AdmitsLocallyFinite.finite_hom
  have hiso : ∀ X Y : C, Nonempty (X ≅ Y) →
      (Module.finrank k (Z ⟶ X) : ℤ) = Module.finrank k (Z ⟶ Y) := by
    rintro X Y ⟨e⟩
    rw [(Linear.homCongr k (Iso.refl Z) e).finrank_eq]
  have hadd : ∀ X Y : C, (Module.finrank k (Z ⟶ X ⊞ Y) : ℤ) =
      Module.finrank k (Z ⟶ X) + Module.finrank k (Z ⟶ Y) := by
    intro X Y
    let e : (Z ⟶ X ⊞ Y) ≃ₗ[k] (Z ⟶ X) × (Z ⟶ Y) :=
      { toFun := fun f => (f ≫ biprod.fst, f ≫ biprod.snd)
        invFun := fun p => biprod.lift p.1 p.2
        map_add' := fun f g => by simp
        map_smul' := fun c f => by simp
        left_inv := fun f => by
          apply biprod.hom_ext <;> simp
        right_inv := fun p => by simp }
    rw [e.finrank_eq, Module.finrank_prod]
    norm_cast
  refine exists_addMonoidHom_of_shortExact (fun Y => (Module.finrank k (Z ⟶ Y) : ℤ)) hiso ?_
  intro S hS U V
  have h1 : PreservesFiniteLimits (tensorLeft U) := by
    have : PreservesLimitsOfSize.{0, 0} (tensorLeft U) :=
      (tensorLeftAdjunction U (Uᘁ)).rightAdjoint_preservesLimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h2 : PreservesFiniteColimits (tensorLeft U) := by
    have : PreservesColimitsOfSize.{0, 0} (tensorLeft U) :=
      (tensorLeftAdjunction (ᘁU) U).leftAdjoint_preservesColimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h3 : PreservesFiniteLimits (tensorRight V) := by
    have : PreservesLimitsOfSize.{0, 0} (tensorRight V) :=
      (tensorRightAdjunction (ᘁV) V).rightAdjoint_preservesLimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h4 : PreservesFiniteColimits (tensorRight V) := by
    have : PreservesColimitsOfSize.{0, 0} (tensorRight V) :=
      (tensorRightAdjunction V (Vᘁ)).leftAdjoint_preservesColimits
    exact ⟨fun J _ _ => inferInstance⟩
  have h5 : PreservesFiniteLimits (tensorLeft U ⋙ tensorRight V) :=
    comp_preservesFiniteLimits _ _
  have h6 : PreservesFiniteColimits (tensorLeft U ⋙ tensorRight V) :=
    comp_preservesFiniteColimits _ _
  exact HasSimpleBiproducts.map_shortExact_of_map_biprod
    (fun Y => (Module.finrank k (Z ⟶ Y) : ℤ)) hiso hadd _
    (hS.map_of_exact (tensorLeft U ⋙ tensorRight V))

end Multiplicity

end GrothendieckRing

end CatLib
