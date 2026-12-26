/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Morphisms of free modules acting on morphisms into a module.
-/
public import CatLib.TensorCategory.FreeModule.Monoidal
public import CatLib.TensorCategory.LocalModule.FreeFunctor

@[expose] public section
/-!
# Morphisms of free modules and morphisms into a module

Let `A` be an algebra of a braided monoidal category `C` and `K` a module over `A`.  A
morphism `g : W ⟶ K` of `C` is the same as a morphism of modules from the free module `W ⊗ A`
to `K`, so a morphism `ψ : V ⟶ W ⊗ A` of free modules carries it to a morphism `V ⟶ K`:
`CatLib.LocalModules.pull K ψ g`.  This is a right action of the category of free modules
(`CatLib.LocalModules.pull_id`, `CatLib.LocalModules.pull_comp`), and for a commutative algebra
it is compatible with the tensor product of free modules and the tensor product over `A` of
local modules: the pull of `(g ⊗ h) ≫ π`, for `π : L ⊗ K ⟶ L ⊗_A K` the projection, along a
tensor product `ψ ⊗ ψ'` is `(pull ψ g ⊗ pull ψ' h) ≫ π`
(`CatLib.LocalModules.pull_tensorHom`).

The file also names two families of morphisms of free modules: `CatLib.TensorCategory.FreeMod.kl f`, the
morphism given by `f : V ⟶ W ⊗ A`, and `CatLib.TensorCategory.FreeMod.counit A W`, the action of `A` on
the free module on `W`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

namespace CatLib.TensorCategory

namespace FreeMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The morphism of free modules from the free module on `V` to the free module on `W` given
by a morphism `V ⟶ W ⊗ A` of `C`. -/
def kl {V W : C} (f : V ⟶ W ⊗ A) : (of V : FreeMod A) ⟶ of W :=
  ⟨f⟩

/-- The morphism of `C` of the morphism of free modules given by `f` is `f`. -/
@[simp]
theorem kl_hom {V W : C} (f : V ⟶ W ⊗ A) : (kl f : (of V : FreeMod A) ⟶ of W).hom = f :=
  rfl

variable (A) in
/-- The action of `A` on the free module on `W`, as a morphism of free modules from the free
module on `W ⊗ A`. -/
def counit (W : C) : (of (W ⊗ A) : FreeMod A) ⟶ of W :=
  kl (𝟙 (W ⊗ A))

/-- The action of `A` on the free module on `W` followed by a morphism of free modules. -/
theorem counit_comp_hom {W : C} {U : FreeMod A} (ψ : of W ⟶ U) :
    (counit A W ≫ ψ).hom = ψ.hom ▷ A ≫ act A U.obj := by
  rw [comp_hom]
  exact Category.id_comp _

/-- A morphism of `C` followed by a morphism of free modules, for free modules on objects. -/
theorem of_inc_comp_hom {V W : C} {U : FreeMod A} (a : V ⟶ W) (g : of W ⟶ U) :
    ((inc a : (of V : FreeMod A) ⟶ of W) ≫ g).hom = a ≫ g.hom :=
  inc_comp_hom (V := of V) (W := of W) a g

variable [BraidedCategory C]

/-- Whiskering on the left by the free module on an object sends the morphism of a morphism of
`C` to that of the whiskered morphism. -/
theorem of_whiskerLeft_inc (V : C) {W W' : C} (a : W ⟶ W') :
    (of V : FreeMod A) ◁ (inc a : (of W : FreeMod A) ⟶ of W') = inc (V ◁ a) :=
  whiskerLeft_inc (of V) (W := of W) (W' := of W') a

/-- Whiskering on the right by the free module on an object sends the morphism of a morphism
of `C` to that of the whiskered morphism. -/
theorem inc_whiskerRight_of {V V' : C} (a : V ⟶ V') (W : C) :
    (inc a : (of V : FreeMod A) ⟶ of V') ▷ (of W : FreeMod A) = inc (a ▷ W) :=
  inc_whiskerRight (V := of V) (V' := of V') a (of W)

/-- The action of `A` on the free module on `W`, whiskered on the right by the free module on
`Z`, moves the factor `A` past `Z`. -/
theorem counit_whiskerRight (W Z : C) :
    counit A W ▷ (of Z : FreeMod A) = kl (slide A W Z) := by
  ext
  rw [whiskerRight_hom]
  exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)

/-- The action of `A` on the free module on `V ⊗ W` is the action on the free module on `W`
whiskered by `V`. -/
theorem inc_associator_comp_whiskerLeft_counit (V W : C) :
    (inc (α_ V W A).hom : (of ((V ⊗ W) ⊗ A) : FreeMod A) ⟶ of (V ⊗ (W ⊗ A))) ≫
      (of V : FreeMod A) ◁ counit A W = counit A (V ⊗ W) := by
  ext
  rw [of_inc_comp_hom, whiskerLeft_hom]
  change (α_ V W A).hom ≫ V ◁ 𝟙 (W ⊗ A) ≫ (α_ V W A).inv = 𝟙 _
  simp

/-- Moving the factor `A` of `(V ⊗ A) ⊗ W` past `W` is the inverse braiding of `W` and `A`
followed by the action on the free module on `W`, whiskered by `V`. -/
theorem inc_associator_comp_whiskerLeft_braiding_counit (V W : C) :
    (inc (α_ V A W).hom : (of ((V ⊗ A) ⊗ W) : FreeMod A) ⟶ of (V ⊗ (A ⊗ W))) ≫
      (of V : FreeMod A) ◁ ((inc (β_ W A).inv : (of (A ⊗ W) : FreeMod A) ⟶ of (W ⊗ A)) ≫
        counit A W) = kl (slide A V W) := by
  ext
  rw [of_inc_comp_hom, whiskerLeft_hom, of_inc_comp_hom]
  change (α_ V A W).hom ≫ V ◁ ((β_ W A).inv ≫ 𝟙 (W ⊗ A)) ≫ (α_ V W A).inv = slide A V W
  rw [Category.comp_id]
  rfl

end FreeMod

end CatLib.TensorCategory

namespace CatLib.LocalModules
open CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- The morphism into a module `K` obtained from a morphism `ψ : V ⟶ W ⊗ A` of free modules
and a morphism `g : W ⟶ K` of `C`: `ψ` followed by `g ⊗ A` and the action of `A` on `K`.  It
is the composite of `ψ`, as a morphism of modules `V ⊗ A ⟶ W ⊗ A`, with the morphism of
modules `W ⊗ A ⟶ K` induced by `g`, restricted to `V`. -/
def pull (K : LocalModules A) {V W : FreeMod A} (ψ : V ⟶ W) (g : W.obj ⟶ K.obj.A) : V.obj ⟶ K.obj.A :=
  ψ.hom ≫ g ▷ A ≫ K.obj.a

/-- The morphism into `K` obtained from `ψ` and `g` is `ψ` followed by `g ⊗ A` and the action of `A`
on `K`. -/
theorem pull_def (K : LocalModules A) {V W : FreeMod A} (ψ : V ⟶ W) (g : W.obj ⟶ K.obj.A) :
    pull K ψ g = ψ.hom ≫ g ▷ A ≫ K.obj.a := rfl

/-- The identity of a free module acts trivially on the morphisms into a module. -/
@[simp]
theorem pull_id (K : LocalModules A) (W : FreeMod A) (g : W.obj ⟶ K.obj.A) : pull K (𝟙 W) g = g :=
  unit_whiskerRight_act K g

/-- The morphism of free modules given by a morphism `a` of `C` acts by composition with
`a`. -/
@[simp]
theorem pull_inc (K : LocalModules A) {V W : C} (a : V ⟶ W) (g : W ⟶ K.obj.A) :
    pull K (FreeMod.inc a : (FreeMod.of V : FreeMod A) ⟶ FreeMod.of W) g = a ≫ g := by
  rw [pull_def, FreeMod.inc_hom, Category.assoc]
  exact congrArg (a ≫ ·) (unit_whiskerRight_act K g)

/-- A composite of morphisms of free modules acts as its factors, one after the other. -/
theorem pull_comp (K : LocalModules A) {V W U : FreeMod A} (ψ₁ : V ⟶ W) (ψ₂ : W ⟶ U)
    (g : U.obj ⟶ K.obj.A) : pull K (ψ₁ ≫ ψ₂) g = pull K ψ₁ (pull K ψ₂ g) := by
  have h : FreeMod.act A U.obj ≫ g ▷ A ≫ K.obj.a = (g ▷ A ≫ K.obj.a) ▷ A ≫ K.obj.a := by
    rw [← FreeMod.act_naturality_assoc, comp_whiskerRight, Category.assoc]
    congr 1
    rw [FreeMod.act, Category.assoc, K.act_mul, Iso.hom_inv_id_assoc]
  simp only [pull_def, FreeMod.comp_hom, Category.assoc, comp_whiskerRight]
  rw [h, comp_whiskerRight, Category.assoc]

/-- The action of the morphisms of free modules commutes with composition with a morphism of
modules. -/
theorem pull_comp_val {K K' : LocalModules A} {V W : FreeMod A} (ψ : V ⟶ W) (g : W.obj ⟶ K.obj.A)
    (f : K ⟶ K') : pull K' ψ (g ≫ f.hom.f) = pull K ψ g ≫ f.hom.f := by
  simp only [pull_def, comp_whiskerRight, Category.assoc, (hom_comm f)]

/-- A morphism of free modules whiskered on the left by the unit object acts as the morphism
itself, up to the left unitors. -/
theorem pull_unit_whiskerLeft (K : LocalModules A) {V W : FreeMod A} (ψ : V ⟶ W)
    (g : W.obj ⟶ K.obj.A) :
    pull K (𝟙_ (FreeMod A) ◁ ψ) ((λ_ W.obj).hom ≫ g) = (λ_ V.obj).hom ≫ pull K ψ g := by
  simp [pull_def, FreeMod.whiskerLeft_hom]

/-- A morphism of free modules whiskered on the right by the unit object acts as the morphism
itself, up to the right unitors. -/
theorem pull_whiskerRight_unit (K : LocalModules A) {V W : FreeMod A} (ψ : V ⟶ W)
    (g : W.obj ⟶ K.obj.A) :
    pull K (ψ ▷ 𝟙_ (FreeMod A)) ((ρ_ W.obj).hom ≫ g) = (ρ_ V.obj).hom ≫ pull K ψ g := by
  have h : FreeMod.slide A W.obj (𝟙_ C) ≫ ((ρ_ W.obj).hom ≫ g) ▷ A =
      (ρ_ (W.obj ⊗ A)).hom ≫ g ▷ A := by
    rw [comp_whiskerRight, ← Category.assoc, FreeMod.slide_unit]
  change (ψ.hom ▷ 𝟙_ C ≫ FreeMod.slide A W.obj (𝟙_ C)) ≫ ((ρ_ W.obj).hom ≫ g) ▷ A ≫ K.obj.a =
    (ρ_ V.obj).hom ≫ ψ.hom ≫ g ▷ A ≫ K.obj.a
  rw [Category.assoc, reassoc_of% h, rightUnitor_naturality_assoc]

section Tensor

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A morphism of free modules whiskered on the left acts on the second factor of a morphism
into a tensor product of local modules. -/
theorem pull_whiskerLeft (L K : LocalModules A) (Z : C) {V W : FreeMod A} (ψ : V ⟶ W)
    (g : Z ⟶ L.obj.A) (h : W.obj ⟶ K.obj.A) :
    pull (L ⊗ K) (FreeMod.of Z ◁ ψ) ((g ⊗ₘ h) ≫ tensorπ L K) =
      (g ⊗ₘ pull K ψ h) ≫ tensorπ L K := by
  simp only [pull_def, FreeMod.whiskerLeft_hom, comp_whiskerRight, Category.assoc]
  rw [tensorπ_act]
  have h1 : (α_ Z W.obj A).inv ≫ (g ⊗ₘ h) ▷ A ≫ (α_ L.obj.A K.obj.A A).hom =
      g ⊗ₘ (h ▷ A) := by
    rw [← cancel_epi (α_ Z W.obj A).hom, Iso.hom_inv_id_assoc, ← tensorHom_id, ← tensorHom_id,
      associator_naturality]
  rw [reassoc_of% h1, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]

/-- A morphism of free modules whiskered on the right acts on the first factor of a morphism
into a tensor product of local modules: the factor `A` that is moved past the second factor
acts on it from the left, which on the tensor product over `A` is the action on the first
factor from the right. -/
theorem pull_whiskerRight (L K : LocalModules A) (Z : C) {V W : FreeMod A} (ψ : V ⟶ W)
    (g : W.obj ⟶ L.obj.A) (h : Z ⟶ K.obj.A) :
    pull (L ⊗ K) (ψ ▷ FreeMod.of Z) ((g ⊗ₘ h) ≫ tensorπ L K) =
      (pull L ψ g ⊗ₘ h) ≫ tensorπ L K := by
  simp only [pull_def, FreeMod.whiskerRight_hom, comp_whiskerRight, Category.assoc]
  rw [tensorπ_act]
  have h1 : FreeMod.slide A W.obj Z ≫ (g ⊗ₘ h) ▷ A =
      ((g ▷ A) ⊗ₘ h) ≫ FreeMod.slide A L.obj.A K.obj.A := by
    rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, ← FreeMod.whiskerRight_slide_assoc,
      ← FreeMod.whiskerLeft_slide, MonoidalCategory.tensorHom_def, Category.assoc]
  have h2 : FreeMod.slide A L.obj.A K.obj.A ≫ (α_ L.obj.A K.obj.A A).hom ≫ L.obj.A ◁ K.obj.a ≫ tensorπ L K =
      L.obj.a ▷ K.obj.A ≫ tensorπ L K := by
    rw [tensorπ_condition, lact_eq_inv K]
    simp [FreeMod.slide]
  rw [reassoc_of% h1, h2, ← tensorHom_id ψ.hom, ← tensorHom_id L.obj.a,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, Category.assoc]

/-- A tensor product of morphisms of free modules acts factor by factor on a morphism into a
tensor product of local modules. -/
theorem pull_tensorHom (L K : LocalModules A) {V W V' W' : FreeMod A} (ψ : V ⟶ W) (ψ' : V' ⟶ W')
    (g : W.obj ⟶ L.obj.A) (h : W'.obj ⟶ K.obj.A) :
    pull (L ⊗ K) (ψ ⊗ₘ ψ') ((g ⊗ₘ h) ≫ tensorπ L K) =
      (pull L ψ g ⊗ₘ pull K ψ' h) ≫ tensorπ L K := by
  rw [MonoidalCategory.tensorHom_def, pull_comp]
  exact (congrArg (pull (L ⊗ K) (ψ ▷ V')) (pull_whiskerLeft L K W.obj ψ' g h)).trans
    (pull_whiskerRight L K V'.obj ψ g (pull K ψ' h))

/-- A tensor product of morphisms of free modules with values in the free modules on two local
modules `L` and `K`, acting on the projection `L ⊗ K ⟶ L ⊗_A K`. -/
theorem pull_tensorHom_tensorπ (L K : LocalModules A) {V V' : FreeMod A} (ψ : V ⟶ FreeMod.of L.obj.A)
    (ψ' : V' ⟶ FreeMod.of K.obj.A) :
    pull (L ⊗ K) (ψ ⊗ₘ ψ') (tensorπ L K) =
      (pull L ψ (𝟙 L.obj.A) ⊗ₘ pull K ψ' (𝟙 K.obj.A)) ≫ tensorπ L K := by
  have h : (𝟙 L.obj.A ⊗ₘ 𝟙 K.obj.A) ≫ tensorπ L K = tensorπ L K := by
    rw [id_tensorHom_id, Category.id_comp]
  exact (congrArg (pull (L ⊗ K) (ψ ⊗ₘ ψ')) h.symm).trans
    (pull_tensorHom L K ψ ψ' (𝟙 L.obj.A) (𝟙 K.obj.A))

end Tensor

end CatLib.LocalModules
