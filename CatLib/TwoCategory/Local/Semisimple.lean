/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:40:04 +08:00
-/
module

public import CatLib.TwoCategory.Local.Equations
public import CatLib.TwoCategory.Local.TwoVect.Bicategory
public import CatLib.TwoCategory.Modules.Semisimple

/-! # Local semisimplicity in 2Vect

The two ways of moving a holonomy past a module functor are natural
in that functor. Their equalizer is the full subcategory supported
on the simple functors satisfying the holonomy square. Compare
Décoppet–Xu, §§2.3 and 3.1 (https://arxiv.org/abs/2307.02843).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t

section Naturality
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  (M N : BraidedModCat.{v,u} k C)

/-- Evaluate the underlying module functor at `m`. -/
def evaluate (m : M.base) : (M.base ⟶ N.base) ⥤ N.base where
  obj F := F.obj.toFunctor.obj m
  map η := η.hom.hom.app m
  map_id _ := rfl
  map_comp _ _ := rfl

instance (m : M.base) : (evaluate M N m).Additive where map_add := by intros; rfl

/-- Move the action past the variable functor. -/
def comparison (X : C) (m : M.base) :
    evaluate M N m ⋙ actionLeft N.base X ⟶ evaluate M N (X ⊙ₗ m) where
  app F := μₗ F.obj.toFunctor X m
  naturality _ _ η := (η.hom.comm X m).symm

theorem σ_natural (X : C) {m n : M.base} (f : m ⟶ n) :
    X ⊴ₗ f ≫ M.σ X n = M.σ X m ≫ X ⊴ₗ f := by
  have h := M.braiding.val.hom.naturality (show (X,m) ⟶ (X,n) from (𝟙 X, f))
  simpa [actionPairs, σ] using h

/-- The holonomy in the source module, evaluated after applying the functor. -/
def source (X : C) (m : M.base) :
    evaluate M N (X ⊙ₗ m) ⟶ evaluate M N (X ⊙ₗ m) where
  app F := F.obj.toFunctor.map (M.σ X m)
  naturality _ _ η := (η.hom.hom.naturality (M.σ X m)).symm

/-- The holonomy in the target module at the image of `m`. -/
def target (X : C) (m : M.base) :
    evaluate M N m ⋙ actionLeft N.base X ⟶ evaluate M N m ⋙ actionLeft N.base X where
  app F := N.σ X (F.obj.toFunctor.obj m)
  naturality _ _ η := σ_natural N X (η.hom.hom.app m)

end Naturality

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type t} [Category.{v} C]
  [MultifusionCategory k C] [BraidedCategory C]
  (M N : BraidedModCat.{v,u} k C)

theorem moduleSemisimple (F : M.base ⟶ N.base) : IsFiniteSemisimple F :=
  LocallyFiniteSemisimple.semisimple (k := k) F

/-- Detection of locality by the simple constituents of a module functor. -/
theorem detected : Local.Detected (preserves M N) := by
  funext F
  apply propext
  constructor
  · intro h i hi X m
    exact (Local.equal_on_summands
      (target M N X m ≫ comparison M N X m)
      (comparison M N X m ≫ source M N X m) (moduleSemisimple M N F)).mp (h X m) i hi
  · intro h X m
    exact (Local.equal_on_summands
      (target M N X m ≫ comparison M N X m)
      (comparison M N X m ≫ source M N X m) (moduleSemisimple M N F)).mpr fun i hi =>
        h i hi X m

instance : (preserves M N).ContainsZero := (detected M N).containsZero
instance : (preserves M N).IsClosedUnderSubobjects := (detected M N).subobjects
instance : (preserves M N).IsClosedUnderQuotients :=
  (detected M N).quotients (moduleSemisimple M N)
instance : (preserves M N).IsClosedUnderFiniteProducts := (detected M N).products

instance homAbelian : Abelian (M ⟶ N) :=
  inferInstanceAs (Abelian (preserves M N).FullSubcategory)

instance homLinear : Linear k (M ⟶ N) :=
  inferInstanceAs (Linear k (preserves M N).FullSubcategory)

/-- The simple local functors are exactly the simple module functors
satisfying the local square. -/
def simpleEquiv : SimpleClass (M ⟶ N) ≃ {i : SimpleClass (M.base ⟶ N.base) // preserves M N i.rep} :=
  (detected M N).simpleEquiv (moduleSemisimple M N)

/-- The actual category of local functors is finite abelian. -/
instance homFinite : FiniteAbelianCategory k (M ⟶ N) := by
  let := LocallyFiniteSemisimple.finite (k := k) M.base N.base
  exact (detected M N).finite (moduleSemisimple M N) k

theorem semisimple (F : M ⟶ N) : IsFiniteSemisimple F :=
  (detected M N).semisimple (moduleSemisimple M N) F

/-- Linear horizontal composition and finite semisimplicity descend
along the fully faithful inclusions of hom categories. -/
instance locallyFiniteSemisimple :
    LocallyFiniteSemisimple k (BraidedModCat.{v,u} k C) where
  whiskerLeft_add _ _ _ _ _ := ObjectProperty.hom_ext _ (LocallyAdditive.whiskerLeft_add _ _ _)
  add_whiskerRight _ _ _ := ObjectProperty.hom_ext _ (LocallyAdditive.add_whiskerRight _ _ _)
  whiskerLeft_smul _ _ _ _ _ := ObjectProperty.hom_ext _ (LocallyLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight _ _ _ := ObjectProperty.hom_ext _ (LocallyLinear.smul_whiskerRight _ _ _)
  homSemisimple M N := Linear.IsFiniteSemisimple.of_finiteAbelian k (M ⟶ N) (semisimple M N)

end CatLib.TwoCategory.TwoVect.BraidedModCat
