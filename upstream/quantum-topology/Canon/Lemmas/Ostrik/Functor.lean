/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The internal Hom functor out of an object of a module category, the algebra of its internal
endomorphisms, and the functor to the right modules of this algebra.
-/
public import Canon.Lemmas.Ostrik.InternalHom
public import Canon.TensorCat.ModuleCategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Bimod

@[expose] public section
/-! # The internal Hom functor and the modules over the internal endomorphisms -/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.Ostrik

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The morphism `Hom(m, n) ⟶ Hom(m, n')` induced by `f : n ⟶ n'`: the one that carries the
evaluation to the evaluation followed by `f`. -/
def ihomMap {n n' : M} (f : n ⟶ n') : (ih n).obj ⟶ (ih n').obj :=
  (ih n').homEquiv _ ((ih n).ev ≫ f)

/-- The induced morphism carries the evaluation to the evaluation followed by the morphism. -/
@[reassoc]
theorem ihomMap_ev {n n' : M} (f : n ⟶ n') :
    ihomMap ih f ⊵ₗ m ≫ (ih n').ev = (ih n).ev ≫ f :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The morphism induced by an identity is the identity. -/
theorem ihomMap_id (n : M) : ihomMap ih (𝟙 n) = 𝟙 (ih n).obj := by
  apply (ih n).hom_ext_ev
  rw [ihomMap_ev, Category.comp_id, id_actionHomLeft, Category.id_comp]

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
theorem ihomMap_comp {n₁ n₂ n₃ : M} (f : n₁ ⟶ n₂) (g : n₂ ⟶ n₃) :
    ihomMap ih (f ≫ g) = ihomMap ih f ≫ ihomMap ih g := by
  apply (ih n₃).hom_ext_ev
  rw [ihomMap_ev, comp_actionHomLeft, Category.assoc, ihomMap_ev, ihomMap_ev_assoc]

/-- The internal Hom functor `n ↦ Hom(m, n)`, for a choice `ih` of internal Homs out of `m`. -/
def ihom : M ⥤ C where
  obj n := (ih n).obj
  map f := ihomMap ih f
  map_id n := ihomMap_id ih n
  map_comp f g := ihomMap_comp ih f g

/-- The algebra of internal endomorphisms of `m`. -/
def endMon : Mon C where
  X := (ih m).obj
  mon :=
    { one := (ih m).unit
      mul := InternalHom.comp (ih m) (ih m) (ih m)
      one_mul := InternalHom.unit_comp _ _
      mul_one := InternalHom.comp_unit _ _
      mul_assoc := InternalHom.comp_assoc _ _ _ _ _ _ }

/-- The right action of the algebra of internal endomorphisms of `m` on `Hom(m, n)`. -/
def ract (n : M) : (ih n).obj ⊗ (ih m).obj ⟶ (ih n).obj :=
  InternalHom.comp (ih m) (ih n) (ih n)

/-- The right action through the evaluation: acting and evaluating is evaluating twice. -/
@[reassoc]
theorem ract_ev (n : M) :
    ract ih n ⊵ₗ m ≫ (ih n).ev =
      (αₗ (ih n).obj (ih m).obj m).hom ≫ (ih n).obj ⊴ₗ (ih m).ev ≫ (ih n).ev :=
  InternalHom.comp_ev _ _ _

/-- The right action is natural. -/
@[reassoc]
theorem ract_ihomMap {n n' : M} (f : n ⟶ n') :
    ract ih n ≫ ihomMap ih f = ihomMap ih f ▷ (ih m).obj ≫ ract ih n' := by
  apply (ih n').hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, ract_ev_assoc, comp_actionHomLeft,
    Category.assoc, ract_ev, whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← action_exchange_assoc, ihomMap_ev]

end Functor

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

include k in
/-- The internal Hom functor is additive when the action is bilinear. -/
theorem ihom_additive : (ihom ih).Additive where
  map_add {n n' f g} := by
    change (ih n').homEquiv _ ((ih n).ev ≫ (f + g)) =
      (ih n').homEquiv _ ((ih n).ev ≫ f) + (ih n').homEquiv _ ((ih n).ev ≫ g)
    rw [Preadditive.comp_add]
    exact InternalHom.homEquiv_add _
      (fun a b => ActionLinear.add_actionHomLeft (k := k) a b m) _ _

/-- The internal Hom functor is linear when the action is bilinear. -/
theorem ihom_linear [(ihom ih).Additive] : (ihom ih).Linear k where
  map_smul {n n'} f r := by
    change (ih n').homEquiv _ ((ih n).ev ≫ (r • f)) = r • (ih n').homEquiv _ ((ih n).ev ≫ f)
    rw [Linear.comp_smul]
    exact InternalHom.homEquiv_smul _
      (fun r _ _ a => ActionLinear.smul_actionHomLeft (k := k) r a m) _ _

end Linear

end TensorCat.Ostrik
