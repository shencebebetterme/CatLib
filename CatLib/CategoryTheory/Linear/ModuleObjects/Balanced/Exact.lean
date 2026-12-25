/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:59:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Quotient


/-! # Balanced descent after applying a right exact functor
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]

variable {D : Type*} [Category* D] [Preadditive D]
  (H : C ⥤ D) [H.Additive] [PreservesFiniteColimits H] (M N : ModuleObjects k K C)

/-- Right exact images of balancing projections remain epic. -/
instance map_q_epi : Epi (H.map (q M N)) := by
  have e : H.map (q M N) = cokernel.π (H.map (relation M N)) ≫
      (PreservesCokernel.iso H (relation M N)).inv := by
    rw [← PreservesCokernel.π_iso_hom H, assoc, Iso.hom_inv_id, comp_id]
    rfl
  rw [e]
  infer_instance

variable {M N} {Z : D}

def descMap (f : H.obj (M.obj ⊗ N.obj) ⟶ Z)
    (h : ∀ a, H.map ((M.ρ a).asHom ▷ N.obj) ≫ f = H.map (M.obj ◁ (N.ρ a).asHom) ≫ f) :
    H.obj (product M N) ⟶ Z :=
  (PreservesCokernel.iso H (relation M N)).hom ≫
    cokernel.desc _ f (by
      apply (p k K).map_ext H
      intro a
      rw [← H.map_comp_assoc, ι_relation, H.map_sub, Preadditive.sub_comp, h,
        sub_self, comp_zero])

@[reassoc] theorem q_descMap (f : H.obj (M.obj ⊗ N.obj) ⟶ Z)
    (h : ∀ a, H.map ((M.ρ a).asHom ▷ N.obj) ≫ f = H.map (M.obj ◁ (N.ρ a).asHom) ≫ f) :
    H.map (q M N) ≫ descMap H f h = f := by
  rw [q, descMap, PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]

variable (M N) (X : C)

instance left_epi [PreservesFiniteColimits (tensorLeft X)] : Epi (X ◁ q M N) :=
  map_q_epi (tensorLeft X) M N

instance right_epi [PreservesFiniteColimits (tensorRight X)] : Epi (q M N ▷ X) :=
  map_q_epi (tensorRight X) M N

end CatLib.ModuleObjects.Balanced
