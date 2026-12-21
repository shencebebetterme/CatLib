/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:26:32 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Frame
public import CatLib.CategoryTheory.CStarSubcategory
public import CatLib.Models.GradedHilbert.CStarCategory

/-! # Operator norms from an orthogonal frame -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Classical
namespace DaggerFrame
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

variable {I : Type*} {S : I → C} (A : DaggerFrame S)

open GradedHilbert
set_option maxHeartbeats 600000

def space (X : C) : GradedHilbert Unit where
  obj := ⟨(Functor.const _).obj (ModuleCat.of ℂ (A.index X → ℂ)),
    Set.toFinite _,fun _ => inferInstanceAs (Module.Finite ℂ (A.index X → ℂ))⟩
  index _ := A.index X
  finiteIndex _ := inferInstance
  basis _ := Pi.basisFun ℂ (A.index X)

variable {X Y : C}

theorem matrix_injective : Function.Injective (fun f : X ⟶ Y => A.matrix f) := by
  intro f g e
  have h (j : A.index X) (i : A.index Y) :
      (A.parts X).incl j ≫ f ≫ (A.parts Y).proj i =
      (A.parts X).incl j ≫ g ≫ (A.parts Y).proj i :=
    A.injective (A.label X j) (A.label Y i) (congrFun (congrFun e i) j)
  have l (j : A.index X) : (A.parts X).incl j ≫ f = (A.parts X).incl j ≫ g := by
    rw [← Category.comp_id f,← Category.comp_id g,← (A.parts Y).total]
    simp only [Preadditive.comp_sum,← Category.assoc]
    simp only [← Category.assoc,Category.assoc ((A.parts X).incl _ ) f,h]
  rw [← Category.id_comp f,← Category.id_comp g,← (A.parts X).total]
  simp only [Preadditive.sum_comp,Category.assoc,l]

def realizeMap (f : X ⟶ Y) : A.space X ⟶ A.space Y :=
  (blockEquiv (A.space X) (A.space Y)).symm (fun _ => A.matrix f)

theorem block_map (f : X ⟶ Y) (a : Unit) :
    block (A.realizeMap f) a = A.matrix f :=
  congrFun ((blockEquiv (A.space X) (A.space Y)).apply_symm_apply (fun _ => A.matrix f)) a

def realize : C ⥤ GradedHilbert Unit where
  obj := A.space
  map f := A.realizeMap f
  map_id X := by
    apply block_ext
    intro a
    rw [block_map,block_id,matrix_id]
  map_comp f g := by
    apply block_ext
    intro a
    rw [block_map,block_comp,block_map,block_map,matrix_comp]

theorem block_realize (f : X ⟶ Y) (a : Unit) :
    block (A.realize.map f) a = A.matrix f := A.block_map f a

instance : A.realize.Faithful where
  map_injective {X Y f g} h := A.matrix_injective
    (by dsimp only; rw [← A.block_realize f (),← A.block_realize g (),h])

instance : A.realize.Additive where
  map_add := by
    intros
    apply block_ext
    intro a
    rw [block_add,block_realize,block_realize,block_realize]
    ext i j
    simp [matrix,Preadditive.comp_add,Preadditive.add_comp]

instance : A.realize.Linear ℂ where
  map_smul := by
    intros
    apply block_ext
    intro a
    rw [block_smul,block_realize,block_realize]
    ext i j
    simp [matrix,Linear.comp_smul,Linear.smul_comp]

variable [DaggerLinear C]

theorem realize_dagger (f : X ⟶ Y) :
    A.realize.map (CatLib.dagger f) = CatLib.dagger (A.realize.map f) := by
  apply block_ext
  intro a
  rw [block_realize, A.matrix_dagger,← A.block_realize f a]
  exact (block_dagger _ _).symm

/-- With an orthogonal frame the operator norm of the coefficient
matrix gives the C*-structure for the original dagger. -/
@[instance_reducible] def cstar [∀ U V : C, FiniteDimensional ℂ (U ⟶ V)] :
    CStarCategory C := CStarCategory.ofFaithful A.realize A.realize_dagger

end DaggerFrame
end CatLib
