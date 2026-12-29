/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:32:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ComponentCount
public import CatLib.FusionCategory.Frobenius.InducedGenerator
public import CatLib.FusionCategory.Frobenius.LinkingPresentation
public import CatLib.FusionCategory.Frobenius.ProjectedTransport
public import CatLib.FusionCategory.Frobenius.DoubleCosetCategorical
public import CatLib.TensorCategory.Module.InternalHomDuality

/-! # Regular induction and the unrestricted double-coset theorem -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter BlockMorita
open TwoCategory TwoCategory.ModCat LocalBlock
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

namespace Linking

/-- Evaluation at the unit identifies this composite of module
functors with right translation by J. -/
def value_regular (N : Modules C) (m : N) (F : N ⟶ regular ℂ C) (J : C)
    (e : F.obj.toFunctor.obj m ≅ J) :
    (regularEnd ℂ C).functor.obj J ≅ (regularHom N).inverse.obj m ≫ F := by
  apply (regularHom (regular ℂ C)).fullyFaithfulFunctor.preimageIso
  exact (λ_ J) ≪≫ e.symm ≪≫ F.obj.toFunctor.mapIso ((regularHom N).counitIso.app m).symm

/-- Include the outgoing functor in the same linking presentation
as the incoming generator. -/
theorem outgoing (N : Modules C) [SimpleObject N] (m : N)
    (F : N ⟶ regular ℂ C) (J : C) (e : F.obj.toFunctor.obj m ≅ J) :
    ∃ P : Presentation C N.carrier, ∃ Y : Block P.v P.u,
      Nonempty ((P.link.base.functor.obj J).obj ≅ P.link.image m ⊗ Y.obj) := by
  let D := family N
  let S := sum D
  let x : Point (regular ℂ C) S := point D false
  let y : Point N S := point D true
  have h : IsZero (x.i ≫ y.p) := offDiagonal D false true (by decide)
  let := endMultifusion ℂ S
  obtain ⟨A,c,f,E,lin,⟨mon⟩⟩ := MultifusionCategory.exists_standard_model ℂ (S ⟶ S)
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : SimpleObject (regular ℂ C) := (simple_regular_iff ℂ C).mpr (FusionCategory.simpleUnit ℂ)
  refine ⟨assemble x y h E,(y.equiv x E).functor.obj F,⟨?_⟩⟩
  exact (x.real x E).mapIso (value_regular N m F J e) ≪≫
    (x.mul y x E ((regularHom N).inverse.obj m) F).symm

end Linking

namespace Local
variable [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C)

theorem regular_generator (J : C) [Simple J] : HasRegularGenerator D J := by
  let := regularLinearModuleCategory (C := C) ℂ
  obtain ⟨B,b,⟨r⟩,sep,s,irr,F,⟨e⟩⟩ := induced_generator D
    (fun Y => ModuleInternalHom.regular J Y) (IsMultifusionCategory.semisimple (k := ℂ))
  let := RightModules.finiteAbelian_of_preservesFiniteColimits ℂ B
  let : Nonempty (SimpleClass (RightModules B)) := ⟨SimpleClass.of (RightModules.regular B)⟩
  let ss := RightModules.semisimple_of_fusion ℂ sep
  let N := ModCat.of ℂ C (RightModules B) ss
  let : SimpleObject N := Linking.simple irr ss
  obtain ⟨P,Y,⟨p⟩⟩ := Linking.outgoing N (RightModules.regular B) F J e
  let L := P.link
  let := L.baseMonoidal
  let := L.baseLinear
  let := SimpleClass.fintype ℂ (Block P.u P.u)
  obtain ⟨T,ht,⟨t⟩⟩ := transport_projection D L.base (J ⊗ Jᘁ)
  let X := L.objects.functor.obj (RightModules.regular B)
  let : Simple X := simple_obj L.objects.functor (RightModules.regular B)
  let h : L.base.functor.obj B ≅ homObj X X :=
    (block P.u P.u).isoMk (LocalTrace.internalHomIso L (regularEndWitness B))
  let d := regular_hom_image L.base J
  refine ⟨P.A,P.cat,P.fusion,P.U,P.V,P.leftSimple,P.rightSimple,P.u,P.v,L.base,
    L.baseMonoidal,L.baseLinear,inferInstance,T,ht,X,Y,inferInstance,⟨p⟩,⟨?_⟩⟩
  exact h.symm ≪≫ L.base.functor.mapIso r ≪≫ t ≪≫
    (T.supportedPart _).congr (T.supportedPart _) d

/-- Corollary 10.6, for either subcategory, with no pivotal or
pseudo-unitarity assumption. -/
theorem corollary10_6 (X : C) [Simple X] (H : ClosedSimpleClasses ℂ C)
    (h : H = D ∨ H = E) :
    IsIntegral ℤ (categoricalMass (doubleCoset D E X) / H.categoricalDim) ∧
    IsIntegral ℤ (fpMass (doubleCoset D E X) / H.fpDim) ∧
    (fpMass (doubleCoset D E X) / H.fpDim < 4 → ∃ n : ℕ, 3 ≤ n ∧
      fpMass (doubleCoset D E X) / H.fpDim = 4 * Real.cos (Real.pi / n) ^ 2) :=
  ⟨corollary10_6_categorical D E X H h (fun i => regular_generator H i.rep),
    corollary10_6_fp D E X H h⟩

section
attribute [local instance] ClosedSimpleClasses.fusionCategory regularLinearModuleCategory
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))
local notation "I" => SimpleClass C

/-- The categorical contribution of a component, indexed without
choosing a representative. -/
def categoricalContribution (o : Component E ss) : ℂ :=
  categoricalMass (Finset.univ.filter fun i : I => Quotient.mk (restrictionSetoid E ss) i = o) /
    E.categoricalDim

/-- Each contribution is the squared norm of a simple object of
a rectangular block, in particular a nonzero algebraic integer. -/
theorem categoricalContribution_factor (o : Component E ss) :
    categoricalContribution E o ≠ 0 ∧ IsIntegral ℤ (categoricalContribution E o) ∧
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : MultifusionCategory ℂ A)
      (U V : A) (_ : Simple U) (_ : Simple V) (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
      (F : Block v u), Simple F ∧ categoricalContribution E o = squared v u F.obj := by
  obtain ⟨i,rfl⟩ := Quotient.exists_rep o
  let := regularLinearModuleCategory (C := C) ℂ
  let := RestrictAction.action E.property.ι C
  let := restriction_linear (M := C) E
  have eq : Finset.univ.filter (fun j : I => Quotient.mk (restrictionSetoid E ss) j =
      Quotient.mk _ i) = component E i.rep := by
    ext j
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, Quotient.eq]
    unfold orbit
    rw [SimpleClass.of_rep]
    exact (simpleSupportIn_rep_iff {j | ActionReachable E.Category i j} j).symm
  obtain ⟨A,c,m,U,V,s,t,u,v,B,b,l,fin,T,ht,X,F,sx,⟨e⟩,⟨a⟩⟩ := regular_generator E i.rep
  obtain ⟨sf,h⟩ := component_factor_of_generator E B T ht i.rep X F e a
  let := simple_underlying v u F
  unfold categoricalContribution
  rw [eq,h]
  exact ⟨squared_ne_zero v u F.property,squared_integral v u F.property,
    A,c,m,U,V,s,t,u,v,F,sf,rfl⟩

/-- The decomposition immediately following Corollary 10.6. -/
theorem categoricalIndex_eq_component_sum [Fintype (Component E ss)] :
    (⊤ : ClosedSimpleClasses ℂ C).categoricalDim / E.categoricalDim =
      ∑ o : Component E ss, categoricalContribution E o := by
  rw [← categoricalMass_subcategory]
  have all : Finset.univ.filter (⊤ : ClosedSimpleClasses ℂ C).mem = Finset.univ := by
    ext i
    simp
    trivial
  rw [all]
  simp only [categoricalContribution, categoricalMass, Finset.sum_filter, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp

end
end Local
end CatLib.Frobenius
