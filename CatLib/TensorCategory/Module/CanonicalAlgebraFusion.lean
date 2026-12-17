/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:58:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraFourthDual
public import CatLib.TensorCategory.Module.CanonicalAlgebraExt
public import CatLib.TensorCategory.Module.CanonicalAlgebraSelfDual

/-! # The canonical algebra in the regular enveloping action (EGNO 7.21.5–6)

The internal Hom and the Frobenius self-duality here are constructed.
The only action identification is the usual formula for acting on the tensor
unit by an exterior pair, (X ⊠ Y) ⊙ 𝟙 ≅ X ⊗ Y.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter Limits MonoidalOpposite
open scoped CategoryTheory.Prod
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] FusionCategory.reverseTensor FiniteAbelianCategory.finite_simples
  Fintype.ofFinite Abelian.hasFiniteBiproducts

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C E : Type (u+1)}
  [Category.{u} C] [Category.{u} E] [FusionCategory k C] [FusionCategory k E]
  (P : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [hJ : P.tensor.obj.Monoidal]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]

/-- The pure-pair functor viewed on the original underlying categories. -/
abbrev exteriorPair := (𝟭 C).prod (mopFunctor C) ⋙ P.tensor.obj

variable (orbit : exteriorPair k P ⋙ actionRight E (𝟙_ C) ≅ tensor C)

local notation "h" => fusionWitness (C := E) k (𝟙_ C)
local notation "A" => fusionObject (C := E) k (𝟙_ C) (𝟙_ C)
local notation "leftOrbit" => HopfBimodule.leftSection (exteriorPair k P) orbit
local notation "rightOrbit" => HopfBimodule.rightSection (exteriorPair k P) orbit

include orbit in
/-- A Frobenius structure on the canonical algebra of the regular enveloping action. -/
def fusionRegularIso : RightModules.dualRegular (endAlgebra (h (𝟙_ C))).X ≅
    RightModules.regular (endAlgebra (h (𝟙_ C))).X := by
  let := FusionCategory.simpleUnit (C := C) k
  exact regularSelfDual k h (IsMultifusionCategory.semisimple (k := k)) (fun X =>
    ⟨_, ((leftOrbit).app X).hom, inferInstance⟩)

/-- The canonical map to the double dual of the regular internal end algebra. -/
def fusionComparison : (A) ≅ (doubleDual E).obj (A) :=
  comparison k (h (𝟙_ C)) (fusionRegularIso k P orbit)

/-- EGNO 7.21.6, with neither the decomposition nor a Frobenius form supplied
as a hypothesis. This trace is the global categorical dimension in k. -/
theorem fusion_dimension (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    quantumDimension k (fusionComparison k P orbit).hom = categoricalDimOfIso k s :=
  exterior_dimension k P (mopEquiv C) (h (𝟙_ C)) (fusionRegularIso k P orbit)
    (leftOrbit).app (rightOrbit).app s

/-- The canonical isomorphism is independent of the choice of right-module
Frobenius self-duality. The diagonal traces agree and all other entries vanish. -/
theorem fusionComparison_unique
    (α : RightModules.dualRegular (endAlgebra (h (𝟙_ C))).X ≅
      RightModules.regular (endAlgebra (h (𝟙_ C))).X) :
    comparison k (h (𝟙_ C)) α = fusionComparison k P orbit := by
  classical
  let r := mopEquiv C
  let d := exteriorDecomposition k P r (h (𝟙_ C)) (leftOrbit).app (rightOrbit).app
  let W (i : SimpleClass C) := P.tensor.obj.obj ((i.repᘁ : C), 𝟙_ Cᴹᵒᵖ) ⊗
    P.tensor.obj.obj (𝟙_ C, mop i.rep)
  let (i : SimpleClass C) : Simple (W i) := Simple.of_iso (diagonalLabelIso k P r i i).symm
  have disjoint (i j : SimpleClass C) (eq : Nonempty (W i ≅ W j)) : i = j := by
    let g := diagonalLabels k P r
    have c := SimpleClass.of_eq_iff.mpr ⟨diagonalLabelIso k P r i i ≪≫ eq.some ≪≫
      (diagonalLabelIso k P r j j).symm⟩
    simp only [SimpleClass.of_rep] at c
    exact congrArg Prod.fst (g.injective c)
  apply Iso.ext
  apply ext_of_diagonal_traces k (W := W) d disjoint (fun i => simpleLift k (W i))
  intro i
  let lift := simpleDoubleDualIso k i
  let a := biproduct.ι W i ≫ d.inv
  let b := d.hom ≫ biproduct.π W i
  have split : a ≫ b = 𝟙 _ := by simp [a,b]
  let part β := exterior_component k P r (h (𝟙_ C)) β (leftOrbit).app (rightOrbit).app i lift a b split
  exact (part α).trans (part (fusionRegularIso k P orbit)).symm

variable (i : SimpleClass C)
local notation "Y" => (i.repᘁ : C)
local notation "DD" => doubleDual C
local notation "W" => Functor.obj (Prod.sectL C (𝟙_ Cᴹᵒᵖ) ⋙ P.tensor.obj) (i.repᘁ) ⊗
  Functor.obj (Prod.sectR (𝟙_ C) Cᴹᵒᵖ ⋙ P.tensor.obj) (mop i.rep)

/-- EGNO 7.21.5. On every simple diagonal summand the associated fourth-dual
map is characterized by the product of the two traces, for any choice of φ. -/
theorem fusion_component_iff (s : i.rep ≅ (DD).obj i.rep)
    (φ : (Y) ≅ (DD).obj (Y)) (v : (Y) ≅ (DD).obj ((DD).obj (Y)))
    (a : (W) ⟶ (A)) (b : (A) ⟶ (W)) (split : a ≫ b = 𝟙 _) :
    a ≫ (fusionComparison k P orbit).hom ≫ (doubleDual E).map b = fourthCoordinate k P i s φ v ↔
      quantumDimension k φ.hom * quantumDimension k (v.hom ≫ (DD).map φ.inv) =
      squaredNormOfIso k s :=
  fourthCoordinate_iff k P i (h (𝟙_ C)) (fusionRegularIso k P orbit)
    (leftOrbit).app (rightOrbit).app s φ v a b split

/-- The map identified by §7.21.5 agrees on each component with the canonical
fourth-dual comparison constructed by its simple trace condition. -/
theorem fusion_component (s : i.rep ≅ (DD).obj i.rep)
    (φ : (Y) ≅ (DD).obj (Y)) (a : (W) ⟶ (A)) (b : (A) ⟶ (W)) (split : a ≫ b = 𝟙 _) :
    a ≫ (fusionComparison k P orbit).hom ≫ (doubleDual E).map b =
      fourthCoordinate k P i s φ ((canonicalFourthDual (C := C) k).app (Y)) :=
  (fourthCoordinate_eq_iff k P i (h (𝟙_ C)) (fusionRegularIso k P orbit)
    (leftOrbit).app (rightOrbit).app s φ _ a b split).mpr rfl

end CatLib.CanonicalAlgebra
