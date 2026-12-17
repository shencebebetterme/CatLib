/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:03:59 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendCoalgebra
public import CatLib.HopfAlgebra.ComoduleCoefficients

/-! # The comparison functor of EGNO 1.10.1

The coevaluation tensor on each fiber gives a coaction. Contraction with
a functional recovers the corresponding natural endomorphism, which proves
both naturality and independence from the basis used to write the coaction.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Module TensorProduct finiteRational
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
  [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

local notation "Q" => Coend F
local notation "E" => CategoryTheory.End F
local notation "basis" => Module.finBasis k

/-- Insert a dual basis and project the last two factors to the coend. -/
def coact (X : C) : F.obj X →ₗ[k] F.obj X ⊗[k] Q :=
  let b := basis (F.obj X)
  ∑ i, (TensorProduct.mk k (F.obj X) Q (b i)).comp (bilinear F X (b.coord i))

theorem coact_apply (X : C) (x : F.obj X) :
    coact F X x = ∑ i, basis (F.obj X) i ⊗ₜ[k] coeff F X ((basis (F.obj X)).coord i) x := by
  simp only [coact, LinearMap.sum_apply]
  rfl

/-- The action of the dual algebra is evaluation of natural endomorphisms. -/
theorem contract_evaluate (a : E) (X : C) (x : F.obj X) :
    contract (F.obj X) (evaluate F a) (coact F X x) = (a.asHom.app X).hom x := by
  rw [coact_apply, map_sum]
  simp only [contract_tmul, evaluate_coeff]
  exact (basis (F.obj X)).sum_repr _

/-- Every map of fibers intertwines the canonical coactions. -/
theorem coact_natural {X Y : C} (f : X ⟶ Y) (x : F.obj X) :
    (F.map f).hom.rTensor Q (coact F X x) = coact F Y ((F.map f).hom x) := by
  apply contract_ext
  intro l
  obtain ⟨a, rfl⟩ := (endEquivDual F).surjective l
  change contract _ (evaluate F a) _ = contract _ (evaluate F a) _
  rw [contract_rTensor, contract_evaluate, contract_evaluate]
  exact congrArg (fun p : F.obj X ⟶ F.obj Y => p.hom x) (a.asHom.naturality f).symm

/-- A fiber of F has a canonical right coaction by the coend. -/
def coaction (X : C) : RightCoaction k Q (F.obj X) where
  coact := coact F X
  coassoc := by
    apply LinearMap.ext
    intro x
    change TensorProduct.assoc k (F.obj X) Q Q ((coact F X).rTensor Q (coact F X x)) =
      (comul F).lTensor (F.obj X) (coact F X x)
    simp only [coact_apply, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      comul_coeff, sum_tmul, tmul_sum, assoc_tmul]
    rw [Finset.sum_comm]
  counit := by
    apply LinearMap.ext
    intro x
    apply (TensorProduct.rid k (F.obj X)).injective
    change contract (F.obj X) (evaluate F 1) (coact F X x) =
      TensorProduct.rid k _ (x ⊗ₜ[k] (1 : k))
    rw [contract_evaluate, rid_tmul, one_smul]
    rfl

/-- The comparison sends each fiber to its finite rational module. -/
def comparison : C ⥤ FiniteRightComodule k Q where
  obj X := (coaction F X).toFiniteRightComodule
  map {X Y} f := ObjectProperty.homMk (ModuleCat.ofHom (R := WithConv (Q →ₗ[k] k))
    (X := (coaction F X).toFiniteRightComodule.obj)
    (Y := (coaction F Y).toFiniteRightComodule.obj) {
    toFun := fun x => (F.map f).hom x
    map_add' := fun x y => map_add (F.map f).hom x y
    map_smul' := fun a x => by
      change (F.map f).hom (contract (F.obj X) a.ofConv (coact F X x)) =
        contract (F.obj Y) a.ofConv (coact F Y ((F.map f).hom x))
      rw [← contract_rTensor, coact_natural] })
  map_id X := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun p : F.obj X ⟶ F.obj X => p.hom x) (F.map_id X)
    exact hx
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun p : F.obj X ⟶ F.obj Z => p.hom x) (F.map_comp f g)
    exact hx

instance [F.Faithful] : (comparison F).Faithful where
  map_injective {X Y} {f g} h := by
    apply F.map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun p : (comparison F).obj X ⟶ (comparison F).obj Y => p.hom.hom x) h
    exact hx

instance [Preadditive C] [F.Additive] : (comparison F).Additive where
  map_add {X Y} f g := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun p : F.obj X ⟶ F.obj Y => p.hom x)
      (show F.map (f + g) = F.map f + F.map g from F.map_add)
    exact hx

/-- The fibers detect every functional on the coend, since their matrix
coefficients span it. This gives dominance without assuming reconstruction. -/
theorem comparison_dominant [Abelian C] [F.Additive] : IsDominant (comparison F) := by
  apply finiteRational.dominant_of_separates _ (comparison F)
  intro a ha
  apply (WithConv.linearEquiv k (Q →ₗ[k] k)).injective
  rw [map_zero]
  change a.ofConv = 0
  obtain ⟨t, ht⟩ := (endEquivDual F).surjective a.ofConv
  rw [← ht]
  apply linear_ext F
  intro X φ x
  change evaluate F t (coeff F X φ x) = 0
  rw [evaluate_coeff, ← contract_evaluate]
  change φ (contract (F.obj X) ((endEquivDual F) t) (coact F X x)) = 0
  rw [ht]
  exact (congrArg φ (show contract (F.obj X) a.ofConv (coact F X x) = 0 from ha X x)).trans
    (map_zero φ)

end CatLib.MatrixCoefficient
