/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:29:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functoriality
public import CatLib.CategoryTheory.Linear.ScalarGenerators
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-! # Centralizers over commutative rings by summing scalar labels -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {D C : Type*} [Category* D] [Category* C]
  [Preadditive D] [Linear k D] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {I : Type} [Finite I] {V : I → D} (s : ScalarGenerators k V) [HasFiniteBiproducts C]
  (A B : D ⥤ C) [A.Additive] [A.Linear k] [B.Additive] [B.Linear k]

namespace ScalarSum

def summand (V : I → D) (A B : D ⥤ C) (i : I) : C :=
  (B.obj (V i))ᘁ ⊗ A.obj (V i)

local notation "S" => summand V A B

def entry (V : I → D) (i : I) : A.obj (V i) ⟶ B.obj (V i) ⊗ ⨁ (summand V A B) :=
  tensorLeftHomEquiv (A.obj (V i)) (B.obj (V i)) (B.obj (V i))ᘁ _
    (biproduct.ι (summand V A B) i)

def family : Family A B (⨁ S) :=
  s.extend (F := A) (G := B ⋙ tensorRight _) (entry A B V)

theorem coeff (i : I) : (family s A B).coeff (V i) = biproduct.ι S i := by
  rw [Family.coeff,family,s.extend_app,entry]
  exact Equiv.symm_apply_apply _ _

def universal : Universal A B where
  obj := ⨁ S
  part := family s A B
  bij N := by
    constructor
    · intro f g h
      apply biproduct.hom_ext'
      intro i
      have e := congrArg (fun p : Family A B N => p.coeff (V i)) h
      rw [Family.post_coeff,Family.post_coeff,coeff] at e
      exact e
    · intro p
      refine ⟨biproduct.desc (f := S) (fun i => p.coeff (V i)),s.ext (fun i => ?_)⟩
      apply (tensorLeftHomEquiv _ (B.obj (V i)) (B.obj (V i))ᘁ N).symm.injective
      change (Family.post _ _).coeff (V i) = p.coeff (V i)
      rw [Family.post_coeff,coeff,biproduct.ι_desc]

theorem formula (Y : D) :
    (universal s A B).part.app Y =
      ∑ a, A.map (s.proj Y a) ≫ entry A B V (s.label Y a) ≫
        B.map (s.incl Y a) ▷ (⨁ S) := rfl

theorem expansion (Y : D) :
    (universal s A B).part.coeff Y =
      ∑ a, ((B.map (s.incl Y a))ᘁ ⊗ₘ A.map (s.proj Y a)) ≫ biproduct.ι S (s.label Y a) := by
  let p := family s A B
  change p.coeff Y = _
  calc
    _ = (B.obj Y)ᘁ ◁ A.map (∑ a, s.proj Y a ≫ s.incl Y a) ≫ p.coeff Y := by
      rw [s.total,A.map_id,whiskerLeft_id,id_comp]
    _ = _ := by
      change (A ⋙ tensorLeft (B.obj Y)ᘁ).map _ ≫ _ = _
      rw [Functor.map_sum,Preadditive.sum_comp]
      dsimp only [Functor.comp_map,tensorLeft,curriedTensor]
      apply Finset.sum_congr rfl
      intro a _
      have h : (B.map (s.incl Y a))ᘁ ▷ _ ≫ p.coeff (V (s.label Y a)) =
          (B.obj Y)ᘁ ◁ A.map (s.incl Y a) ≫ p.coeff Y := p.dinatural (s.incl Y a)
      rw [A.map_comp,whiskerLeft_comp,assoc,← h,MonoidalCategory.tensorHom_def',assoc]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (coeff s A B _))

end ScalarSum

variable {W : I → C} (w : ScalarGenerators k W)

def scalarCentralizer (T : C ⥤ C) [T.Additive] [T.Linear k] : Centralizer T :=
  fun X => ScalarSum.universal w (tensorLeft X) T

namespace Centralizer
variable {T : C ⥤ C} (P : Centralizer T)

instance additive : P.functor.Additive where
  map_add {X Y} f g := by
    change P.map (f + g) = P.map f + P.map g
    symm
    apply P.map_unique
    intro Z
    simp [Preadditive.comp_add,Preadditive.add_comp,P.natural]

instance linear : P.functor.Linear k where
  map_smul {X Y} f a := by
    change P.map (a • f) = a • P.map f
    symm
    apply P.map_unique
    intro Z
    simp [Linear.comp_smul,Linear.smul_comp,P.natural]

end Centralizer
end CatLib.HopfDouble
