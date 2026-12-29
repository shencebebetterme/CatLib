/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:30:43 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Classification
public import CatLib.Models.VerlindeTwo.TensorBifunctor

/-! # The truncated tensor functor is induced by ordinary tensor products

The quantum trace radical is a tensor ideal. Compare the descended
Kronecker product with the product in multiplicity coordinates by
extending the normalized comparisons on the three generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open QuantumSL2.Generators.Summand (tensorObj tensorMap)
open CategoryTheory
open MonoidalCategory hiding tensorObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "Q" => Quotient hq
local notation "T" => curriedTensor (Quotient hq)
local notation "H" => quotientTensor hq
local notation "P" => project hq

def onWeights (a b : Weight) :
    V hq a ⊗ V hq b ≅ ((H).obj (V hq a)).obj (V hq b) :=
  tensorPair hq a b ≪≫ (P).mapIso (tensorPairIso hq a b).symm

def onSimples (i j : SimpleClass Q) :
    i.rep ⊗ j.rep ≅ ((H).obj i.rep).obj j.rep := by
  let a := (simpleEquiv hq).symm i
  let b := (simpleEquiv hq).symm j
  let f := eqToIso (congrArg SimpleClass.rep ((simpleEquiv hq).apply_symm_apply i).symm) ≪≫
    repIso hq a
  let g := eqToIso (congrArg SimpleClass.rep ((simpleEquiv hq).apply_symm_apply j).symm) ≪≫
    repIso hq b
  exact (f ⊗ᵢ g) ≪≫ onWeights hq a b ≪≫
    ((H).obj (V hq a)).mapIso g.symm ≪≫ ((H).mapIso f.symm).app j.rep

scoped instance : (T).Additive where
  map_add := by intros; ext; simp

scoped instance : (T).Linear k where
  map_smul := by intros; ext; simp

scoped instance (X : Q) : ((T).obj X).Additive := inferInstanceAs (tensorLeft X).Additive
scoped instance (X : Q) : ((T).obj X).Linear k := inferInstanceAs ((tensorLeft X).Linear k)

/-- The product in multiplicity coordinates and the quotient of the
ordinary module tensor product agree naturally in both variables. -/
def tensorComparison : T ≅ H :=
  Semisimple.bilinearIso k (split hq) (semisimple hq) (split hq) (semisimple hq)
    (T) (H) (onSimples hq)

def tensorComparisonAt (X Y : Q) : X ⊗ Y ≅ ((H).obj X).obj Y :=
  ((tensorComparison hq).app X).app Y

/-- The tensor product of arbitrary summands is computed by the
coproduct and its matrices, including all divided powers. -/
def tensorModules (X Y : Summand hq) :
    (P).obj X ⊗ (P).obj Y ≅ (P).obj (tensorObj X Y) :=
  tensorComparisonAt hq _ _

theorem tensorModules_naturality {X Y X' Y' : Summand hq} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((P).map f ⊗ₘ (P).map g) ≫ (tensorModules hq X' Y').hom =
      (tensorModules hq X Y).hom ≫ (P).map (tensorMap f g) := by
  let u := (tensorComparison hq).hom
  have e := NatTrans.congr_app (u.naturality ((P).map f)) ((P).obj Y)
  have h := (u.app ((P).obj X')).naturality ((P).map g)
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← quotientTensor_map]
  simp only [NatTrans.comp_app] at e
  change ((T).map ((P).map f)).app ((P).obj Y) ≫
    ((T).obj ((P).obj X')).map ((P).map g) ≫ (u.app _).app _ =
    (u.app _).app _ ≫ _ ≫ _
  rw [h, ← Category.assoc, e, Category.assoc]

end CatLib.VerlindeTwo.Summand
