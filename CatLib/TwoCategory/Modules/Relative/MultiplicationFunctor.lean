/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:10:52 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Free
public import CatLib.TwoCategory.Modules.Relative.Multiplication

/-! # The tensor action on a bimodule given by two commuting tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

universe v
variable (k : Type*) [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {L : Cᴹᵒᵖ ⥤ E} {R : D ⥤ E} [L.Monoidal] [R.Monoidal]
    [L.Additive] [R.Additive] [L.Linear k] [R.Linear k] (t : CommutingTranslations L R)

local notation "M" => ofCommutingTranslations k t

/-- Left tensoring on E defines a bimodule endofunctor. -/
def multiplication (X : E) : (M) ⟶ (M) :=
  ⟨t.multiply X, (regular k E).leftBy X⟩

/-- A morphism acts on left translations by right whiskering. -/
def multiplicationMap {X Y : E} (f : X ⟶ Y) : multiplication k t X ⟶ multiplication k t Y :=
  ObjectProperty.homMk ⟨(curriedTensor E).map f,
    fun A m => (associator_naturality_left f m (L.obj (mop A))).symm,
    fun B m => (associator_naturality_left f m (R.obj B.unmop)).symm⟩

/-- Composition of left translations reverses the order of the tensor factors. -/
def multiplicationFunctor : Eᴹᵒᵖ ⥤ EndMonoidal (M) where
  obj X := multiplication k t X.unmop
  map f := multiplicationMap k t f.unmop
  map_id X := hom_ext ((curriedTensor E).map_id X.unmop)
  map_comp f g := hom_ext ((curriedTensor E).map_comp f.unmop g.unmop)

local notation "F" => multiplicationFunctor k t

instance : (F).Additive where
  map_add {_ _} f g := hom_ext (NatTrans.ext (funext fun m =>
    MonoidalPreadditive.add_whiskerRight (X := (show E from m)) f.unmop g.unmop))

instance : (F).Linear k where
  map_smul {_ _} f a := hom_ext (NatTrans.ext (funext fun m =>
    (tensorRight (show E from m)).map_smul a f.unmop))

/-- The unit comparison is the inverse of the ordinary left unitor. -/
def multiplicationUnit : 𝟙_ (EndMonoidal (M)) ≅ (F).obj (𝟙_ Eᴹᵒᵖ) :=
  ObjectProperty.isoMk _ (BimoduleFunctor.isoMk (leftUnitorNatIso E).symm
    (by
      intro A m
      change E at m
      change 𝟙 _ ≫ (λ_ (m ⊗ L.obj (mop A))).inv =
        (λ_ m).inv ▷ L.obj (mop A) ≫ (α_ _ _ _).hom
      monoidal)
    (by
      intro B m
      change E at m
      change 𝟙 _ ≫ (λ_ (m ⊗ R.obj B.unmop)).inv =
        (λ_ m).inv ▷ R.obj B.unmop ≫ (α_ _ _ _).hom
      monoidal))

/-- The compositor of left multiplication uses the inverse associator. -/
def multiplicationTensor (X Y : Eᴹᵒᵖ) :
    (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) := by
  let i : tensorLeft X.unmop ⋙ tensorLeft Y.unmop ≅ tensorLeft (Y.unmop ⊗ X.unmop) :=
    NatIso.ofComponents (fun m => (α_ Y.unmop X.unmop m).symm)
      (fun f => associator_inv_naturality_right _ _ f)
  refine ObjectProperty.isoMk _ (BimoduleFunctor.isoMk i ?_ ?_)
  · intro A m
    let Z := L.obj (mop A)
    change ((α_ Y.unmop (X.unmop ⊗ m) Z).hom ≫ Y.unmop ◁ (α_ X.unmop m Z).hom) ≫
      (α_ Y.unmop X.unmop (m ⊗ Z)).inv =
      (α_ Y.unmop X.unmop m).inv ▷ Z ≫ (α_ _ _ _).hom
    monoidal
  · intro B m
    let Z := R.obj B.unmop
    change ((α_ Y.unmop (X.unmop ⊗ m) Z).hom ≫ Y.unmop ◁ (α_ X.unmop m Z).hom) ≫
      (α_ Y.unmop X.unmop (m ⊗ Z)).inv =
      (α_ Y.unmop X.unmop m).inv ▷ Z ≫ (α_ _ _ _).hom
    monoidal

instance : (F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := multiplicationUnit k t
  μIso := multiplicationTensor k t
  μIso_hom_natural_left := fun f Y => hom_ext (NatTrans.ext (funext fun m =>
    associator_inv_naturality_middle Y.unmop f.unmop m))
  μIso_hom_natural_right := fun X g => hom_ext (NatTrans.ext (funext fun m =>
    associator_inv_naturality_left g.unmop X.unmop m))
  associativity X Y Z := by
    apply hom_ext
    apply NatTrans.ext
    funext m
    change E at m
    change Z.unmop ◁ (α_ Y.unmop X.unmop m).inv ≫
      (α_ Z.unmop (Y.unmop ⊗ X.unmop) m).inv ≫ (α_ Z.unmop Y.unmop X.unmop).inv ▷ m =
      𝟙 _ ≫ (α_ Z.unmop Y.unmop (X.unmop ⊗ m)).inv ≫ (α_ (Z.unmop ⊗ Y.unmop) X.unmop m).inv
    monoidal
  left_unitality X := by
    apply hom_ext
    apply NatTrans.ext
    funext m
    change E at m
    change 𝟙 _ = X.unmop ◁ (λ_ m).inv ≫ (α_ X.unmop (𝟙_ E) m).inv ≫ (ρ_ X.unmop).hom ▷ m
    monoidal
  right_unitality X := by
    apply hom_ext
    apply NatTrans.ext
    funext m
    change E at m
    change 𝟙 _ = (λ_ (X.unmop ⊗ m)).inv ≫ (α_ (𝟙_ E) X.unmop m).inv ≫ (λ_ X.unmop).hom ▷ m
    monoidal }

end CatLib.FiniteSemisimpleBimoduleCategory
