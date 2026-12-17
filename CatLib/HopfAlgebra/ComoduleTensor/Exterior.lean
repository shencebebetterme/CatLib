/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:22:51 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.ExteriorCoaction
public import CatLib.CategoryTheory.Abelian.Deligne
public import Mathlib.RingTheory.Flat.CategoryTheory

/-! # The exterior product of finite comodule categories (EGNO 1.11.2)

The exterior coaction defines a functor of pairs. Restricting to either
variable and forgetting the coaction gives tensoring by a fixed vector
space. This proves bilinearity and exactness in both variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory Limits MonoidalCategory RightCoaction
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

local notation "C" => FiniteRightComodule k A
local notation "D" => FiniteRightComodule k B
local notation "P" => FiniteRightComodule k (A ⊗[k] B)

/-- Exterior product of finite comodules over two coalgebras. -/
def exterior (X : C) (Y : D) : P :=
  (X.coaction.exterior Y.coaction).toFiniteRightComodule

/-- The underlying vector space is the tensor product of the two underlying spaces. -/
def exteriorEquiv (X : C) (Y : D) : (exterior X Y).obj ≃ₗ[k] X.obj ⊗[k] Y.obj :=
  (X.coaction.exterior Y.coaction).underlyingEquiv

/-- The action of the exterior product on a pair of maps. -/
def exteriorHom {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    exterior X Y ⟶ exterior X' Y' :=
  RightCoaction.homMk _ _ (TensorProduct.map (linear f) (linear g))
    ((show IsColinear X.coaction X'.coaction (linear f) from map_coact f).exterior
      (show IsColinear Y.coaction Y'.coaction (linear g) from map_coact g))

theorem exteriorEquiv_naturality {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : (exterior X Y).obj) :
    exteriorEquiv X' Y' (linear (exteriorHom f g) z) =
      TensorProduct.map (linear f) (linear g) (exteriorEquiv X Y z) := rfl

variable (k A B)

/-- The bifunctor with coefficient coalgebra A ⊗ B. -/
def exteriorFunctor : C × D ⥤ P where
  obj Z := exterior Z.1 Z.2
  map f := exteriorHom f.1 f.2
  map_id Z := by
    apply hom_ext
    intro z
    apply (exteriorEquiv Z.1 Z.2).injective
    change TensorProduct.map (LinearMap.id : Z.1.obj →ₗ[k] Z.1.obj)
      (LinearMap.id : Z.2.obj →ₗ[k] Z.2.obj) (exteriorEquiv Z.1 Z.2 z) = _
    rw [TensorProduct.map_id]
    rfl
  map_comp {X Y Z} f g := by
    apply hom_ext
    intro z
    apply (exteriorEquiv Z.1 Z.2).injective
    exact (TensorProduct.map_map (linear g.1) (linear g.2) (linear f.1) (linear f.2)
      (exteriorEquiv X.1 X.2 z)).symm

variable {k A B}

private lemma exact_linear_of_forget_iso {E : Type*} [Category* E] [Abelian E] [Linear k E]
    {F : E ⥤ C} {G : E ⥤ ModuleCat.{u} k} [G.Linear k] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ⋙ forget k A ≅ G) :
    rightExactLinear k E C F ∧ PreservesFiniteLimits F := by
  have : PreservesFiniteLimits (F ⋙ forget k A) := preservesFiniteLimits_of_natIso e.symm
  have : PreservesFiniteColimits (F ⋙ forget k A) := preservesFiniteColimits_of_natIso e.symm
  have : (F ⋙ forget k A).Linear k := Functor.linear_of_iso k e.symm
  refine ⟨⟨preservesFiniteColimits_of_reflects_of_preserves F (forget k A), ?_⟩,
    preservesFiniteLimits_of_reflects_of_preserves F (forget k A)⟩
  constructor
  intro X Y f r
  apply (forget k A).map_injective
  rw [(forget k A).map_smul r (F.map f)]
  exact (F ⋙ forget k A).map_smul r f

variable (A) in
/-- Exactness and linearity in the first variable. -/
theorem exterior_exact_left (Y : D) :
    rightExactLinear k C P (Prod.sectL C Y ⋙ exteriorFunctor k A B) ∧
      PreservesFiniteLimits (Prod.sectL C Y ⋙ exteriorFunctor k A B) := by
  have : PreservesFiniteColimits (tensorRight ((forget k B).obj Y)) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
  apply exact_linear_of_forget_iso (G := forget k A ⋙ tensorRight ((forget k B).obj Y))
  exact NatIso.ofComponents (fun X => (exteriorEquiv X Y).toModuleIso) (fun _ => rfl)

variable (B) in
/-- Exactness and linearity in the second variable. -/
theorem exterior_exact_right (X : C) :
    rightExactLinear k D P (Prod.sectR X D ⋙ exteriorFunctor k A B) ∧
      PreservesFiniteLimits (Prod.sectR X D ⋙ exteriorFunctor k A B) := by
  apply exact_linear_of_forget_iso (G := forget k B ⋙ tensorLeft ((forget k A).obj X))
  exact NatIso.ofComponents (fun Y => (exteriorEquiv X Y).toModuleIso) (fun _ => rfl)

variable (k A B) in
/-- The exterior bifunctor in the category of EGNO Definition 1.11.1. -/
def exteriorBilinear :
    RightExactBilinearFunctor k C D P :=
  ⟨exteriorFunctor k A B, fun Y => (exterior_exact_left A Y).1,
    fun X => (exterior_exact_right B X).1⟩

end CatLib.FiniteRightComodule
