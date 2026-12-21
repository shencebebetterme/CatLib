/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:32:19 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.GradedModule
public import CatLib.CategoryTheory.Abelian.Topologizing.Transformations
public import CatLib.TensorCategory.Module.RestrictedPairing

/-! # Coarsening a group grading by a group action -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}

variable (γ)

def component (g : G) : Topologizing C where
  obj := γ.grade g
  zero := (γ.grade g).prop_zero
  sub f _ := (γ.grade g).prop_of_mono f
  quot f _ := (γ.grade g).prop_of_epi f
  sum {A B} p q := (γ.grade g).prop_of_iso (biprod.isoProd A B).symm
    ((γ.grade g).prop_prod A B p q)

theorem decomposition : Topologizing.Decomposition γ.component where
  separated := fun _ _ e X a b => (IsZero.iff_id_eq_zero _).mpr (γ.disjoint a b e _)
  total X := by
    obtain ⟨n,A,t,p,r,j,h⟩ := γ.pieces X
    unfold Topologizing.Span
    rw [← h]
    exact Topologizing.Supported.sum _ _ fun i _ =>
      Topologizing.Supported.single (t i) ⟨A i,p i,r i,j i,rfl⟩

def sector (x y : I) : Topologizing C := γ.decomposition.block (fun g => g • x) y

theorem sectors (x : I) : Topologizing.Decomposition (γ.sector x) :=
  γ.decomposition.regroup _

variable {γ}

theorem in_sector (p : γ.grade g X) (e : g • x = y) : (γ.sector x y).obj X :=
  γ.decomposition.present (fun g => g • x) e _ p

theorem sector_unit (γ : TensorGrading G C) (x : I) : (γ.sector x x).obj (𝟙_ C) :=
  in_sector γ.one (one_smul G x)

theorem sector_act [∀ m : M, (actionRight C m).Additive]
    (W : GradedModule γ I M) (p : (γ.sector x y).obj X) (q : (W.part x).obj m) :
    (W.part y).obj (X ⊙ₗ m) := by
  obtain ⟨s,f,h,t⟩ := p
  let F := actionRight C m
  have a := congrArg (fun u => F.map u) t
  rw [F.map_sum,F.map_id] at a
  apply (W.part y).of_sum a
  intro i w
  obtain ⟨A,b,u,v,e⟩ := h i w
  have d : (W.part y).obj (A ⊙ₗ m) := i.property ▸ W.action (g := i.val) b q
  exact ⟨_,d,F.map u,F.map v,by rw [← F.map_comp,e]⟩

variable [MonoidalPreadditive C]

theorem sector_tensor (p : (γ.sector y z).obj X) (q : (γ.sector x y).obj Y) :
    (γ.sector x z).obj (X ⊗ Y) := by
  obtain ⟨s,f,h,t⟩ := p
  let F := tensorRight Y
  have a := congrArg (fun u => F.map u) t
  rw [F.map_sum,F.map_id] at a
  apply (γ.sector x z).of_sum a
  intro i w
  obtain ⟨A,b,u,v,e⟩ := h i w
  have d : (γ.sector x z).obj (A ⊗ Y) := by
    apply γ.decomposition.block_map (fun g => g • x) (tensorLeft A) q
    intro j r B c
    exact in_sector (γ.tensor (g := i.val) b c)
      (by rw [mul_smul,r]; exact i.property)
  exact ⟨_,d,F.map u,F.map v,by rw [← F.map_comp,e]⟩

instance monoidal_sector (γ : TensorGrading G C) (x : I) :
    (γ.sector x x).obj.IsMonoidal where
  prop_unit := sector_unit γ x
  prop_tensor _ _ := sector_tensor

instance right_sector (γ : TensorGrading G C) (x y : I) :
    RestrictedTensor.RightStable (γ.sector x x).obj (γ.sector x y).obj :=
  ⟨sector_tensor⟩

instance left_sector (γ : TensorGrading G C) (x y : I) :
    RestrictedTensor.LeftStable (γ.sector y y).obj (γ.sector x y).obj :=
  ⟨sector_tensor⟩

end CatLib.TensorGrading
