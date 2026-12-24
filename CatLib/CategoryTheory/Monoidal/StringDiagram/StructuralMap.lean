/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:52:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.StructuralIso

/-! # Mapping structural paths by braided functors

Lax functors intertwine the structural maps via comparison morphisms.
Strong functors preserve all path equalities and faithful strong ones
reflect them as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Boundary
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] (c : I → C) (F : C ⥤ D)

instance Boundary.join_isIso [F.Monoidal] (a : Boundary I) : IsIso (a.join c F) := by
  induction a with
  | empty => exact inferInstanceAs (IsIso (ε F))
  | wire => exact inferInstanceAs (IsIso (𝟙 _))
  | pair a b ih jh =>
    rw [join]
    infer_instance

namespace StructuralPath
variable [BraidedCategory C] [BraidedCategory D] {a b : Boundary I}

@[reassoc] theorem join_hom [F.LaxBraided] (p : StructuralPath I a b) :
    a.join c F ≫ F.map (p.iso c).hom = (p.iso (F.obj ∘ c)).hom ≫ b.join c F := by
  induction p with
  | refl => simp [iso]
  | symm p h =>
    rw [iso, iso, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← h,
      Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  | trans p q h k =>
    simp only [iso, Iso.trans_hom, F.map_comp, Category.assoc, ← k]
    rw [← Category.assoc, h, Category.assoc]
  | pair p q h k =>
    simp only [iso, tensorIso_hom, join, Category.assoc, ← μ_natural,
      tensorHom_comp_tensorHom_assoc, h, k]
  | assoc =>
    simp only [iso, join, obj, Category.assoc, ← tensorHom_comp_whiskerRight_assoc,
      ← tensorHom_comp_whiskerLeft_assoc, associativity, associator_naturality_assoc]
  | left =>
    simp only [iso, join, obj, tensorHom_def', Category.assoc, ← left_unitality,
      leftUnitor_naturality]
  | swap =>
    simp only [iso, join, obj, Category.assoc, Functor.LaxBraided.braided, braiding_naturality_assoc]

theorem map_eq [F.Braided] (p q : StructuralPath I a b)
    (h : (p.iso c).hom = (q.iso c).hom) :
    (p.iso (F.obj ∘ c)).hom = (q.iso (F.obj ∘ c)).hom := by
  apply (cancel_mono (b.join c F)).mp
  rw [← join_hom, ← join_hom, h]

theorem reflect_eq [F.Braided] [F.Faithful] (p q : StructuralPath I a b)
    (h : (p.iso (F.obj ∘ c)).hom = (q.iso (F.obj ∘ c)).hom) :
    (p.iso c).hom = (q.iso c).hom := by
  apply F.map_injective
  apply (cancel_epi (a.join c F)).mp
  rw [join_hom, join_hom, h]

end StructuralPath
end CatLib.StringDiagram
