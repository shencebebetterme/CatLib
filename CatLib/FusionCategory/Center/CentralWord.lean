/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:23:38 +08:00
-/
module

public import CatLib.FusionCategory.Center.SphericalAverage
public import CatLib.LinearAlgebra.TensorWord

/-! # Ordered tensor products of central vectors and functionals

For an ordered family of central objects form its right-associated tensor
product. The maps to its unit multiplicity spaces in the center are given
by tensoring in the underlying category followed by the canonical projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory MonoidalPreadditive MonoidalLinear
open PiTensorProduct
open scoped Classical TensorProduct
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

variable {J : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]

def vectorProduct (V W : C) : (𝟙_ C ⟶ V) →ₗ[ℂ] (𝟙_ C ⟶ W) →ₗ[ℂ] (𝟙_ C ⟶ V ⊗ W) :=
  LinearMap.mk₂ ℂ tensorVector
    (by intros; rw [tensorVector,add_tensor,Preadditive.comp_add]; rfl)
    (by intros; simp only [tensorVector,tensorHom_def,smul_whiskerRight,Linear.smul_comp,
      Linear.comp_smul])
    (by intros; rw [tensorVector,tensor_add,Preadditive.comp_add]; rfl)
    (by intros; simp only [tensorVector,tensorHom_def,whiskerLeft_smul,Linear.comp_smul])

def functionalProduct (V W : C) :
    (V ⟶ 𝟙_ C) →ₗ[ℂ] (W ⟶ 𝟙_ C) →ₗ[ℂ] (V ⊗ W ⟶ 𝟙_ C) :=
  LinearMap.mk₂ ℂ tensorFunctional
    (by intros; rw [tensorFunctional,add_tensor,Preadditive.add_comp]; rfl)
    (by intros; simp only [tensorFunctional,tensorHom_def,smul_whiskerRight,Linear.smul_comp])
    (by intros; rw [tensorFunctional,tensor_add,Preadditive.add_comp]; rfl)
    (by intros; simp only [tensorFunctional,tensorHom_def,whiskerLeft_smul,Linear.comp_smul,
      Linear.smul_comp])

variable (Z : J → Center C)

def word : List J → Center C
  | [] => 𝟙_ (Center C)
  | j :: l => Z j ⊗ word l

def vectorStep (j : J) (l : List J) :
    (𝟙_ C ⟶ (Z j).1) →ₗ[ℂ] (𝟙_ C ⟶ (word Z l).1) →ₗ[ℂ] (𝟙_ C ⟶ (word Z (j :: l)).1) :=
  vectorProduct _ _

def functionalStep (j : J) (l : List J) :
    ((Z j).1 ⟶ 𝟙_ C) →ₗ[ℂ] ((word Z l).1 ⟶ 𝟙_ C) →ₗ[ℂ] ((word Z (j :: l)).1 ⟶ 𝟙_ C) :=
  functionalProduct _ _

def wordVector (l : List J) (u : ∀ j, 𝟙_ C ⟶ (Z j).1) : 𝟙_ C ⟶ (word Z l).1 :=
  TensorWord.eval (W := fun l => 𝟙_ C ⟶ (word Z l).1)
    (𝟙 (𝟙_ C)) (vectorStep Z) l u

def wordFunctional (l : List J) (f : ∀ j, (Z j).1 ⟶ 𝟙_ C) : (word Z l).1 ⟶ 𝟙_ C :=
  TensorWord.eval (W := fun l => (word Z l).1 ⟶ 𝟙_ C)
    (𝟙 (𝟙_ C)) (functionalStep Z) l f

variable (l : List J) (nd : l.Nodup) (all : ∀ j, j ∈ l)

/-- The map φ in ENO, §4. -/
def centralVectors (nd : l.Nodup) (all : ∀ j, j ∈ l) :
    (⨂[ℂ] j, 𝟙_ C ⟶ (Z j).1) →ₗ[ℂ] (𝟙_ (Center C) ⟶ word Z l) :=
  (projectVector (word Z l)).comp (TensorWord.linear (W := fun t => 𝟙_ C ⟶ (word Z t).1)
    (𝟙 (𝟙_ C)) (vectorStep Z) l nd all)

/-- The map ψ in ENO, §4. -/
def centralFunctionals (nd : l.Nodup) (all : ∀ j, j ∈ l) :
    (⨂[ℂ] j, (Z j).1 ⟶ 𝟙_ C) →ₗ[ℂ] (word Z l ⟶ 𝟙_ (Center C)) :=
  (projectFunctional (word Z l)).comp (TensorWord.linear (W := fun t => (word Z t).1 ⟶ 𝟙_ C)
    (𝟙 (𝟙_ C)) (functionalStep Z) l nd all)

theorem centralVectors_tprod (u : ∀ j, 𝟙_ C ⟶ (Z j).1) :
    centralVectors Z l nd all (tprod ℂ u) = projectVector (word Z l) (wordVector Z l u) := by
  rw [centralVectors,LinearMap.comp_apply,TensorWord.linear_tprod]
  rfl

theorem centralFunctionals_tprod (f : ∀ j, (Z j).1 ⟶ 𝟙_ C) :
    centralFunctionals Z l nd all (tprod ℂ f) =
      projectFunctional (word Z l) (wordFunctional Z l f) := by
  rw [centralFunctionals,LinearMap.comp_apply,TensorWord.linear_tprod]
  rfl

variable (p : PivotalStructure C)

/-- The normalized coefficient is multiplicative on ordered products,
even when some of the entries repeat. -/
theorem coefficient_word (u : ∀ j, 𝟙_ C ⟶ (Z j).1) (f : ∀ j, (Z j).1 ⟶ 𝟙_ C)
    (X : C) [Simple X] :
    coefficient p (word Z l) (wordVector Z l u) (wordFunctional Z l f) X /
      pivotalDimension ℂ p X =
    (l.map fun j => coefficient p (Z j) (u j) (f j) X / pivotalDimension ℂ p X).prod := by
  have nz : pivotalDimension ℂ p X ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := X) (p.iso.app X)
  induction l with
  | nil =>
    let e := 𝟙 (𝟙_ (Center C))
    change pair e.f (transfer p X _ e.f) / _ = 1
    have h : pair e.f e.f = 1 := (pair_iff _ _).mpr (by rw [one_smul]; exact id_comp _)
    rw [transfer_central,map_smul,smul_eq_mul,h,mul_one,div_self nz]
  | cons j t ih =>
    change coefficient p (Z j ⊗ word Z t) (tensorVector (u j) (wordVector Z t u))
      (tensorFunctional (f j) (wordFunctional Z t f)) X / _ = _
    rw [List.map_cons,List.prod_cons,← ih,coefficient_tensor,div_mul_div_comm,div_div]

variable [Fintype J] [Fintype (SimpleClass C)]
local notation "G" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

/-- ENO, Proposition 4.3, with the weight written as
`dᵢ² ∏ⱼ (cⱼᵢ/dᵢ)` to cover all arities including zero. -/
theorem spherical_moment (hs : p.IsSpherical) (u : ∀ j, 𝟙_ C ⟶ (Z j).1)
    (f : ∀ j, (Z j).1 ⟶ 𝟙_ C) :
    ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 *
      ∏ j, coefficient p (Z j) (u j) (f j) i.rep / pivotalDimension ℂ p i.rep =
    G * pair (centralVectors Z l nd all (tprod ℂ u)) (centralFunctionals Z l nd all (tprod ℂ f)) := by
  rw [centralVectors_tprod,centralFunctionals_tprod,← coefficient_average p hs]
  have e : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all i))
  apply Finset.sum_congr rfl
  intro i _
  rw [← e,List.prod_toFinset _ nd,← coefficient_word]
  have nz : pivotalDimension ℂ p i.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep)
  field_simp

end CatLib.FusionCenter
