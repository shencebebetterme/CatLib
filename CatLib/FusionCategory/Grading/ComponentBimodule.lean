/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:34:47 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.TensorCategory.Module.RestrictedTensor
public import CatLib.FusionCategory.Morita.InvertibleClasses

/-! # Homogeneous components as bimodule categories

For any grading of a fusion category `C`, each homogeneous component
`C_g` is a finite semisimple `C₁`-bimodule category. Tensor multiplication
`C_g × C_h ⥤ C_{gh}` is balanced, separately right exact and linear. For
a faithful grading every object of `C_{gh}` is a retract of such a tensor
product. See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy
theory*, §6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- A functor `F` into a full subcategory is right exact and linear whenever
its composite with the inclusion is isomorphic to a right exact linear functor. -/
theorem rightExactLinear_of_fullyFaithful (k : Type*) [Field k]
    {M N V : Type*} [Category* M] [Category* N] [Category* V]
    [Abelian M] [Abelian N] [Abelian V] [Linear k M] [Linear k N] [Linear k V]
    (U : N ⥤ V) [U.Full] [U.Faithful] [U.Linear k] (F : M ⥤ N)
    (G : M ⥤ V) [PreservesFiniteColimits G] [G.Linear k] (e : G ≅ F ⋙ U) :
    rightExactLinear k M N F := by
  let : PreservesFiniteColimits (F ⋙ U) := preservesFiniteColimits_of_natIso e
  let : (F ⋙ U).Linear k := Functor.linear_of_iso k e
  refine ⟨preservesFiniteColimits_of_reflects_of_preserves F U, ⟨fun f r => ?_⟩⟩
  apply U.map_injective
  exact ((F ⋙ U).map_smul r f).trans (U.map_smul r _).symm

/-- Splitting the coevaluation of a nonzero object `m` gives, for every
`X`, a retract `X ↪ m ⊗ (mᘁ ⊗ X) ↠ X`. -/
def FusionCategory.tensorDualRetract (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (m X : C) (nz : 𝟙 m ≠ 0) : Retract X (m ⊗ (mᘁ ⊗ X)) := by
  let := FusionCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi m (mᘁ : C) nz).1
  let := FusionCategory.projective k (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  let i := η_ m (mᘁ : C)
  let p : Retract (𝟙_ C) (m ⊗ mᘁ) := ⟨i, Injective.factorThru (𝟙 _) i, Injective.comp_factorThru ..⟩
  exact ((Retract.ofIso (λ_ X).symm).trans (p.map (tensorRight X))).trans
    (Retract.ofIso (α_ m (mᘁ : C) X))

namespace FusionGrading
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- The homogeneous category `C_g` is finite abelian, even for a degree
outside the support of the grading. -/
instance componentFiniteAbelian (g : G) : FiniteAbelianCategory k (γ.Component g) := by
  let (i : SimpleClass C) := FusionCategory.projective k i.rep
  exact simpleSupport.finiteAbelian {i | γ.degree i = g} k
    (IsMultifusionCategory.semisimple (k := k))

/-- Objects in `C_g` decompose as finite sums of its own simple objects. -/
theorem componentSemisimple (g : G) (m : γ.Component g) : IsFiniteSemisimple m := by
  let (i : SimpleClass C) := FusionCategory.projective k i.rep
  exact simpleSupport.semisimple {i | γ.degree i = g}
    (IsMultifusionCategory.semisimple (k := k)) m

instance componentLeftStable (g : G) :
    RestrictedTensor.LeftStable (γ.component k C 1) (γ.component k C g) where
  tensor hx hm := by simpa using γ.tensor_support hx hm

instance componentRightStable (g : G) :
    RestrictedTensor.RightStable (γ.component k C 1) (γ.component k C g) where
  tensor hm hx := by simpa using γ.tensor_support hm hx

/-- Restrict a linear right-exact endofunctor of `C` from one degree to another. -/
theorem component_rightExact {g h : G} (F : γ.Component g ⥤ γ.Component h)
    (H : C ⥤ C) [PreservesFiniteColimits H] [H.Linear k]
    (e : (γ.component k C g).ι ⋙ H ≅ F ⋙ (γ.component k C h).ι) :
    rightExactLinear k (γ.Component g) (γ.Component h) F := by
  let := (γ.componentExact g).2
  exact rightExactLinear_of_fullyFaithful k (γ.component k C h).ι F _ e

/-- Tensoring on either side makes `C_g` a finite semisimple
`(C₁,C₁)`-bimodule category with the ambient associator as interchange. -/
def componentBimodule (g : G) :
    letI := γ.neutralFusionCategory
    FiniteSemisimpleBimoduleCategory k (γ.Component 1) (γ.Component 1) := by
  letI := γ.neutralFusionCategory
  exact {
    carrier := γ.Component g
    semisimple := γ.componentSemisimple g
    leftAt := fun m => γ.component_rightExact _ (tensorRight m.obj) (Iso.refl _)
    leftBy := fun X => γ.component_rightExact _ (tensorLeft X.obj) (Iso.refl _)
    rightAt := fun m => γ.component_rightExact _ (tensorLeft m.obj) (Iso.refl _)
    rightBy := fun Y => γ.component_rightExact _ (tensorRight Y.obj) (Iso.refl _) }

/-- Graded multiplication `C_g × C_h ⥤ C_{gh}`, balanced over the neutral
component via the ambient associator. -/
abbrev balancedTensor (g h : G) :=
  RestrictedTensor.balanced (γ.component k C 1) (γ.component k C g)
    (γ.component k C h) (γ.component k C (g*h)) γ.tensor_support

/-- Graded multiplication is separately right exact and `k`-linear. -/
theorem balancedTensor_rightExact (g h : G) :
    rightExactBilinear k (γ.Component g) (γ.Component h) (γ.Component (g*h))
      (γ.balancedTensor g h).toFunctor := by
  constructor
  · intro n
    apply γ.component_rightExact _ (tensorRight n.obj)
    refine NatIso.ofComponents (fun m => Iso.refl (m.obj ⊗ n.obj)) ?_
    intro m m' f
    change f.hom ▷ n.obj ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ⊗ₘ 𝟙 n.obj)
    rw [tensorHom_id, Category.comp_id, Category.id_comp]
  · intro m
    apply γ.component_rightExact _ (tensorLeft m.obj)
    refine NatIso.ofComponents (fun n => Iso.refl (m.obj ⊗ n.obj)) ?_
    intro n n' f
    change m.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 m.obj ⊗ₘ f.hom)
    rw [id_tensorHom, Category.comp_id, Category.id_comp]

/-- For any fixed nonzero `m ∈ C_g`, every object `X ∈ C_{gh}` is a
retract of the product of `m` with `mᘁ ⊗ X ∈ C_h`. -/
theorem exists_retract_balancedTensor_of_nonzero {g h : G} (m : γ.Component g)
    (nz : 𝟙 m.obj ≠ 0) (X : γ.Component (g*h)) :
    ∃ n : γ.Component h, Nonempty (Retract X ((γ.balancedTensor g h).toFunctor.obj (m,n))) := by
  let n : γ.Component h := ⟨m.objᘁ ⊗ X.obj, by
    simpa using γ.tensor_support (γ.rightDual_support m.property) X.property⟩
  let p := FusionCategory.tensorDualRetract k m.obj X.obj nz
  let P := γ.component k C (g*h)
  exact ⟨n, ⟨⟨P.homMk p.i, P.homMk p.r, P.hom_ext p.retract⟩⟩⟩

/-- For a faithful grading every object of `C_{gh}` is a direct summand
of a single tensor `m ⊗ n`, with `m ∈ C_g` and `n ∈ C_h`. -/
theorem exists_retract_balancedTensor (faithful : Function.Surjective γ.degree)
    (g h : G) (X : γ.Component (g*h)) :
    ∃ (m : γ.Component g) (n : γ.Component h),
      Nonempty (Retract X ((γ.balancedTensor g h).toFunctor.obj (m,n))) := by
  obtain ⟨i,hi⟩ := faithful g
  let m : γ.Component g := ⟨i.rep, (γ.component_simple_rep g i).mpr hi⟩
  exact ⟨m, γ.exists_retract_balancedTensor_of_nonzero m (id_nonzero i.rep) X⟩

end FusionGrading
end CatLib
