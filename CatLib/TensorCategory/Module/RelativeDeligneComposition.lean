/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:29:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneCompositor

/-! # Tensoring pairs of module endofunctors

For a balanced product `T : M × N ⥤ P`, the induced endofunctors on `P`
form a strong monoidal functor under composition. Each of the coherence
diagrams can be checked after evaluation on exterior objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped CategoryTheory.Prod
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000
universe v u
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
local notation "D" => RightExactModuleFunctor Cᴹᵒᵖ M M k × RightExactModuleFunctor C N N k

/-- The endofunctor induced by a pair of module endofunctors, in
diagrammatic composition order. -/
def endProduct : D ⥤ (P ⥤ P) :=
  T.moduleFunctorProduct T ⋙ (rightExactLinear k P P).ι

local notation "J" => T.endProduct
local notation "B" => T.tensor.obj.toFunctor
local notation "b" m:max n:max => (B).obj (m,n)
local notation "f₁" F:max => (F).1.obj.toFunctor
local notation "f₂" F:max => (F).2.obj.toFunctor

theorem endProduct_exact (F : D) : rightExactLinear k P P ((J).obj F) :=
  (T.mapModuleFunctors T F.1 F.2).property

def endTensor (F G : D) : (J).obj F ⋙ (J).obj G ≅ (J).obj (F ⊗ G) :=
  T.mapComposite T T F.1 F.2 G.1 G.2

def pureIso (F : D) (m : M) (n : N) :
    ((J).obj F).obj (b m n) ≅ b ((f₁ F).obj m) ((f₂ F).obj n) :=
  T.mapModuleFunctorsApp T F.1 F.2 m n

local notation "a" F:max m:max n:max => T.pureIso F m n

@[reassoc] theorem endTensor_app (F G : D) (m : M) (n : N) :
    (T.endTensor F G).hom.app (b m n) ≫ (a (F ⊗ G) m n).hom =
      ((J).obj G).map (a F m n).hom ≫ (a G ((f₁ F).obj m) ((f₂ F).obj n)).hom :=
  T.mapComposite_app T T F.1 F.2 G.1 G.2 m n

@[reassoc] theorem endMap_app {F G : D} (s : F ⟶ G) (m : M) (n : N) :
    ((J).map s).app (b m n) ≫ (a G m n).hom =
      (a F m n).hom ≫ (B).map (s.1.hom.hom.app m ×ₘ s.2.hom.hom.app n) :=
  T.moduleFunctorProduct_map_app T s.1 s.2 m n

@[reassoc] theorem pureIso_natural (F : D) {m m' : M} {n n' : N}
    (r : m ⟶ m') (s : n ⟶ n') :
    ((J).obj F).map ((B).map (r ×ₘ s)) ≫ (a F m' n').hom =
      (a F m n).hom ≫ (B).map ((f₁ F).map r ×ₘ (f₂ F).map s) :=
  (T.mapModuleFunctorsIso T F.1 F.2).hom.hom.naturality (r ×ₘ s)

@[reassoc] theorem endMap_id_app {F G : D} (s : F ⟶ G)
    (m : M) (n : N) (p : (f₁ F).obj m = (f₁ G).obj m) (q : (f₂ F).obj n = (f₂ G).obj n)
    (r : s.1.hom.hom.app m = eqToHom p) (t : s.2.hom.hom.app n = eqToHom q) :
    ((J).map s).app (b m n) ≫ (a G m n).hom =
      (a F m n).hom ≫ (B).map (eqToHom p ×ₘ eqToHom q) := by
  rw [endMap_app, r, t]

theorem endTensor_left {F F' : D} (s : F ⟶ F') (G : D) :
    (J).map s ▷ (J).obj G ≫ (T.endTensor F' G).hom =
      (T.endTensor F G).hom ≫ (J).map (s ▷ G) := by
  apply T.ext_of_rightExact (rightExactLinear_comp k P (T.endProduct_exact F)
    (T.endProduct_exact G)) (T.endProduct_exact (F' ⊗ G))
  intro m n
  apply (cancel_mono (a (F' ⊗ G) m n).hom).mp
  change (((J).obj G).map (((J).map s).app (b m n)) ≫ (T.endTensor F' G).hom.app (b m n)) ≫ _ =
    ((T.endTensor F G).hom.app (b m n) ≫ ((J).map (s ▷ G)).app (b m n)) ≫ _
  rw [Category.assoc, endTensor_app, ← Functor.map_comp_assoc, endMap_app, Functor.map_comp,
    Category.assoc, pureIso_natural, Category.assoc, endMap_app, T.endTensor_app_assoc]
  rfl

theorem endTensor_right {G G' : D} (F : D) (s : G ⟶ G') :
    (J).obj F ◁ (J).map s ≫ (T.endTensor F G').hom =
      (T.endTensor F G).hom ≫ (J).map (F ◁ s) := by
  apply T.ext_of_rightExact (rightExactLinear_comp k P (T.endProduct_exact F)
    (T.endProduct_exact G)) (T.endProduct_exact (F ⊗ G'))
  intro m n
  apply (cancel_mono (a (F ⊗ G') m n).hom).mp
  change (((J).map s).app (((J).obj F).obj (b m n)) ≫ (T.endTensor F G').hom.app (b m n)) ≫ _ =
    ((T.endTensor F G).hom.app (b m n) ≫ ((J).map (F ◁ s)).app (b m n)) ≫ _
  rw [Category.assoc, endTensor_app, ← NatTrans.naturality_assoc, endMap_app,
    Category.assoc, endMap_app, T.endTensor_app_assoc]
  rfl

theorem endTensor_assoc (F G H : D) :
    (T.endTensor F G).hom ▷ (J).obj H ≫ (T.endTensor (F ⊗ G) H).hom ≫
      (J).map (α_ F G H).hom =
    (α_ ((J).obj F) ((J).obj G) ((J).obj H)).hom ≫
      (J).obj F ◁ (T.endTensor G H).hom ≫ (T.endTensor F (G ⊗ H)).hom := by
  apply T.ext_of_rightExact (rightExactLinear_comp k P
    (rightExactLinear_comp k P (T.endProduct_exact F) (T.endProduct_exact G))
    (T.endProduct_exact H)) (T.endProduct_exact (F ⊗ G ⊗ H))
  intro m n
  apply (cancel_mono (a (F ⊗ G ⊗ H) m n).hom).mp
  have h : ((J).map (α_ F G H).hom).app (b m n) ≫ (a (F ⊗ G ⊗ H) m n).hom =
      (a ((F ⊗ G) ⊗ H) m n).hom := by
    rw [T.endMap_app]
    change _ ≫ (B).map (𝟙 _) = _
    rw [(B).map_id, Category.comp_id]
  change (((J).obj H).map ((T.endTensor F G).hom.app (b m n)) ≫
    (T.endTensor (F ⊗ G) H).hom.app (b m n) ≫ ((J).map (α_ F G H).hom).app (b m n)) ≫ _ =
    (𝟙 _ ≫ (T.endTensor G H).hom.app (((J).obj F).obj (b m n)) ≫
      (T.endTensor F (G ⊗ H)).hom.app (b m n)) ≫ _
  rw [Category.id_comp, Category.assoc, Category.assoc, h, endTensor_app,
    ← Functor.map_comp_assoc, endTensor_app, Functor.map_comp, Category.assoc,
    Category.assoc, endTensor_app, ← NatTrans.naturality_assoc, endTensor_app]
  rfl

theorem endTensor_unit_left (F : D) :
    (λ_ ((J).obj F)).hom = T.mapIdentity.inv ▷ (J).obj F ≫
      (T.endTensor (𝟙_ D) F).hom ≫ (J).map (λ_ F).hom := by
  apply T.ext_of_rightExact (T.endProduct_exact F) (T.endProduct_exact F)
  intro m n
  apply (cancel_mono (a F m n).hom).mp
  have h : ((J).map (λ_ F).hom).app (b m n) ≫ (a F m n).hom = (a ((𝟙_ D) ⊗ F) m n).hom := by
    rw [endMap_app]
    change _ ≫ (B).map (𝟙 _) = _
    rw [(B).map_id, Category.comp_id]
  change 𝟙 _ ≫ _ = (((J).obj F).map (T.mapIdentity.inv.app (b m n)) ≫
    (T.endTensor (𝟙_ D) F).hom.app (b m n) ≫ ((J).map (λ_ F).hom).app (b m n)) ≫ _
  rw [Category.assoc, Category.assoc, h, endTensor_app, ← Functor.map_comp_assoc]
  change _ = ((J).obj F).map (T.mapIdentity.inv.app (b m n) ≫
    (T.mapModuleFunctorsApp T _ _ m n).hom) ≫ _
  rw [← mapIdentity_app, Iso.inv_hom_id_app, ((J).obj F).map_id]
  rfl

theorem endTensor_unit_right (F : D) :
    (ρ_ ((J).obj F)).hom = (J).obj F ◁ T.mapIdentity.inv ≫
      (T.endTensor F (𝟙_ D)).hom ≫ (J).map (ρ_ F).hom := by
  apply T.ext_of_rightExact (T.endProduct_exact F) (T.endProduct_exact F)
  intro m n
  apply (cancel_mono (a F m n).hom).mp
  have h : ((J).map (ρ_ F).hom).app (b m n) ≫ (a F m n).hom = (a (F ⊗ (𝟙_ D)) m n).hom := by
    rw [endMap_app]
    change _ ≫ (B).map (𝟙 _) = _
    rw [(B).map_id, Category.comp_id]
  change 𝟙 _ ≫ _ = (T.mapIdentity.inv.app (((J).obj F).obj (b m n)) ≫
    (T.endTensor F (𝟙_ D)).hom.app (b m n) ≫ ((J).map (ρ_ F).hom).app (b m n)) ≫ _
  rw [Category.assoc, Category.assoc, h, endTensor_app]
  have he : (a (𝟙_ D) ((f₁ F).obj m) ((f₂ F).obj n)).hom =
      T.mapIdentity.hom.app (b ((f₁ F).obj m) ((f₂ F).obj n)) :=
    (T.mapIdentity_app _ _).symm
  rw [he]
  erw [← T.mapIdentity.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp]
  rfl

instance : (J).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := T.mapIdentity.symm
    μIso := T.endTensor
    μIso_hom_natural_left := T.endTensor_left
    μIso_hom_natural_right := T.endTensor_right
    associativity := T.endTensor_assoc
    left_unitality := T.endTensor_unit_left
    right_unitality := T.endTensor_unit_right }

open Functor.LaxMonoidal

@[reassoc] theorem endProduct_ε_app (m : M) (n : N) :
    (ε (J)).app (b m n) ≫ (T.mapModuleFunctorsApp T (𝟙_ _) (𝟙_ _) m n).hom = 𝟙 _ := by
  rw [← mapIdentity_app]
  exact T.mapIdentity.inv_hom_id_app _

@[reassoc] theorem endProduct_μ_app (F G : D) (m : M) (n : N) :
    (μ (J) F G).app (b m n) ≫ (T.mapModuleFunctorsApp T (F.1 ⊗ G.1) (F.2 ⊗ G.2) m n).hom =
      ((J).obj G).map (T.mapModuleFunctorsApp T F.1 F.2 m n).hom ≫
        (T.mapModuleFunctorsApp T G.1 G.2 ((f₁ F).obj m) ((f₂ F).obj n)).hom :=
  T.endTensor_app F G m n

end CatLib.RelativeDeligneTensorProduct
