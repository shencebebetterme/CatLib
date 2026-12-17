/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:43:46 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InvertibleComponents

/-! # A coherent system of products of the homogeneous bimodules

For a faithful grading, `componentFactorSystem` packages the relative
Deligne products, the natural comparison between the two iterated products
and the triangle and pentagon identities. The class of the neutral
component is regular by `componentClass_one`. These are the multiplication
and associativity data of ENO, *Fusion categories and homotopy theory*, §8.

The components retain their individual categories, including their separate
copies of the zero object. The comparison with the tagged homogeneous
category identifies the resulting pentagon with its trivial scalar defect.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe vT uT u
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- An arbitrary family of jointly natural comparisons between the two
iterated multiplication functors `C_g × C_h × C_l ⥤ C_{g(hl)}`. -/
abbrev ComponentComparisons :=
  ∀ g h l : G, γ.componentTripleLeft g h l ≅ γ.componentTripleRight g h l

/-- Evaluate a family of comparisons in the ambient category. Every
inclusion `C_{g(hl)} ⥤ C` is fully faithful. -/
abbrev compareAt (a : γ.ComponentComparisons) {g h l : G}
    (m : γ.Component g) (n : γ.Component h) (p : γ.Component l) :
    (m.obj ⊗ n.obj) ⊗ p.obj ⟶ m.obj ⊗ n.obj ⊗ p.obj :=
  ((a g h l).hom.app (m,n,p)).hom

/-- A system of relative products with the given homogeneous multiplication,
the inherited unit constraints and a coherent choice of associators.
The equations compare arrows on the actual objects, including nonsimple ones. -/
structure ComponentFactorSystem where
  /-- Multiplication equivalences `C_g ⊠_{C₁} C_h ≃ C_l` for `gh = l`. -/
  product {g h l : G} (e : g*h = l) :
    BimoduleTensorProduct.{vT,uT} k (γ.Component 1) (γ.Component 1) (γ.Component 1)
      (γ.Component g) (γ.Component h) (γ.Component l)
  /-- Each representing bifunctor agrees with the given balanced multiplication. -/
  realizes {g h l : G} (e : g*h = l) : (product e).tensor.obj = γ.balancedTensorTo e
  /-- The natural reassociation maps, before imposing coherence. -/
  associator : γ.ComponentComparisons
  /-- The reassociation at the middle unit agrees with the two unit constraints. -/
  triangle {g h : G} (m : γ.Component g) (n : γ.Component h) :
    γ.compareAt associator m (𝟙_ (γ.Component 1)) n ≫
      m.obj ◁ ((γ.componentLeftUnitor h).hom.app n).hom =
      ((γ.componentRightUnitor g).hom.app m).hom ▷ n.obj
  /-- The pentagon of the threefold product comparisons. -/
  pentagon {g h l t : G} (m : γ.Component g) (n : γ.Component h)
      (p : γ.Component l) (q : γ.Component t) :
    γ.compareAt associator m n p ▷ q.obj ≫
        γ.compareAt associator m (γ.componentMul n p) q ≫ m.obj ◁ γ.compareAt associator n p q =
      γ.compareAt associator (γ.componentMul m n) p q ≫
        γ.compareAt associator m n (γ.componentMul p q)

/-- A faithful grading gives coherent products on the invertible
`C₁`-bimodule categories `C_g`. -/
def componentFactorSystem (hf : γ.IsFaithful) : γ.ComponentFactorSystem.{vT,uT} where
  product e := γ.componentProductTo hf e
  realizes _ := rfl
  associator := γ.componentAssociator
  triangle := γ.component_triangle
  pentagon := γ.component_pentagon

/-- The inclusion of `C_g` among the tagged homogeneous objects records
the degree even on the zero object. -/
abbrev tagComponent {g : G} (m : γ.Component g) : γ.Homogeneous := ⟨g, m.obj, m.property⟩

/-- The tagged reassociation agrees on the nose with the comparison from
the factor system of a faithful grading. -/
theorem componentFactorSystem_associator (hf : γ.IsFaithful) {g h l : G}
    (m : γ.Component g) (n : γ.Component h) (p : γ.Component l) :
    γ.compareAt (γ.componentFactorSystem.{vT,uT} hf).associator m n p =
      (γ.homogeneousReassociation.α (γ.tagComponent m) (γ.tagComponent n)
        (γ.tagComponent p)).hom := rfl

section
variable {K H : Type u} [Field K] [IsAlgClosed K] [Group H] {D : Type*} [Category* D]
    [FusionCategory K D] [Fintype (SimpleClass D)] (δ : FusionGrading K D H)

/-- The homogeneous tensor product of an existing faithful extension has
vanishing obstruction in `H⁴(H,Kˣ)`. -/
theorem component_obstruction₄_eq_zero (hf : δ.IsFaithful) :
    (δ.homogeneous_defect hf).obstruction₄ = 0 := by
  rw [(δ.homogeneous_defect hf).obstruction₄_eq_zero_iff]
  exact ⟨1, ((δ.homogeneous_defect hf).rescale_pentagon_iff 1).mpr (by
    change (1 : H → H → H → H → Kˣ) * TensorReassociation.fourDifferential 1 = 1
    rw [map_one, one_mul])⟩
end

end CatLib.FusionGrading
