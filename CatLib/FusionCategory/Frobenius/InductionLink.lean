/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:36:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InducedGenerator
public import CatLib.FusionCategory.Frobenius.LinkingTriple
public import CatLib.FusionCategory.Frobenius.ProjectedTransport

/-! # The three-corner construction of the functor in Proposition 10.3 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter BlockMorita
open TwoCategory TwoCategory.ModCat LocalBlock
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

abbrev modulesOver (B : Mon C) [Simple (RightModules.regular B.X)] : Modules C := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits ℂ B.X
  exact ModCat.of ℂ C (RightModules B.X) (semisimple_of_simple_regular ℂ B.X)

variable [Fintype (SimpleClass C)]

/-- The presentation of induction by C-modules over the projected end.
The chosen algebra acts by evaluation through its map to the internal end. -/
structure Induction (E : ClosedSimpleClasses ℂ C) (N : Modules C) (J : N) (H : C) where
  B : Mon C
  [reg : Simple (RightModules.regular B.X)]
  projected : B.X ≅ (E.supportedPart H).obj
  link : Triple (modulesOver B) N
  G : modulesOver B ⟶ N
  generator : G.obj.toFunctor.obj (RightModules.regular B.X) ≅ J

attribute [instance] Induction.reg

namespace Induction
variable {E : ClosedSimpleClasses ℂ C} {N : Modules C} {J : N} {H : C}

theorem exists_induction [SimpleObject N] [Simple J] {D : N.carrier → C}
    (E : ClosedSimpleClasses ℂ C) (a : ∀ Y, ModuleInternalHom C J Y (D Y)) :
    Nonempty (Induction E N J (D J)) := by
  obtain ⟨B,b,⟨r⟩,_,s,irr,F,⟨e⟩⟩ := Local.induced_generator E a N.semisimple
  let := RightModules.finiteAbelian_of_preservesFiniteColimits ℂ B
  let : Nonempty (SimpleClass (RightModules B)) := ⟨SimpleClass.of (RightModules.regular B)⟩
  let : SimpleObject (modulesOver (C := C) ⟨B⟩) := Linking.simple irr (semisimple_of_simple_regular ℂ B)
  exact ⟨{ B := ⟨B⟩, reg := s, projected := r, link := triple (modulesOver ⟨B⟩) N, G := F, generator := e }⟩

variable (R : Induction E N J H)

abbrev X := R.link.src.objects.functor.obj (RightModules.regular R.B.X)
abbrev Y := R.link.tgt.objects.functor.obj J
abbrev F := R.link.cells.functor.obj R.G

instance simpleX : Simple R.X := by
  let := R.reg
  exact simple_obj R.link.src.objects.functor _
instance simpleY [Simple J] : Simple R.Y := simple_obj R.link.tgt.objects.functor _

def product : R.Y.obj ≅ R.X.obj ⊗ R.F.obj :=
  (block R.link.u R.link.w).ι.mapIso (R.link.tgt.objects.functor.mapIso R.generator.symm) ≪≫
    R.link.value R.G _

instance simpleF [Simple J] : Simple R.F := simple_factor R.X R.F R.Y R.product

/-- Simplicity in the module functor category itself. -/
theorem simple_functor [Simple J] : Simple R.G := by
  let Z := R.link.cells
  let := Functor.additive_of_preserves_binary_products Z.functor
  exact Functor.simple_of_simple_obj Z.functor R.G

def lifted_end : R.link.tgt.base.functor.obj (E.supportedPart H).obj ≅ homObj R.X R.X := by
  let := R.reg
  let r : R.link.src.base.functor.obj R.B.X ≅ homObj R.X R.X :=
    (block R.link.u R.link.u).isoMk (LocalTrace.internalHomIso R.link.src
      (Local.regularEndWitness R.B.X))
  rw [← R.link.base_eq]
  exact R.link.src.base.functor.mapIso R.projected.symm ≪≫ r

variable [Simple J] (a : ModuleInternalHom C J J H)

def target_end : R.link.tgt.base.functor.obj H ≅ homObj R.Y R.Y :=
  (block R.link.u R.link.u).isoMk (LocalTrace.internalHomIso R.link.tgt a)

include a in
theorem diagonal [Fintype (SimpleClass (Block R.link.u R.link.u))] :
    ∃ T : ClosedSimpleClasses ℂ (Block R.link.u R.link.u),
      (∀ Z, T.property (R.link.tgt.base.functor.obj Z) ↔ E.property Z) ∧
      Nonempty (homObj R.X R.X ≅ (T.supportedPart (homObj R.Y R.Y)).obj) := by
  let := R.link.tgt.baseLinear
  let := R.link.tgt.baseMonoidal
  obtain ⟨T,ht,⟨t⟩⟩ := Local.transport_projection E R.link.tgt.base H
  exact ⟨T,ht,⟨R.lifted_end.symm ≪≫ t ≪≫
    (T.supportedPart _).congr (T.supportedPart _) (R.target_end a)⟩⟩

include a in
/-- Equation (10.7) with the internal ends in the original category. -/
theorem index_eq :
    fusionFPDim ℂ H / fusionFPDim ℂ (E.supportedPart H).obj =
      fusionFPDim ℂ (homObj R.F R.F) := by
  let B := R.link.tgt.base.functor
  let := R.link.tgt.baseMonoidal
  let : B.Additive := Functor.additive_of_preserves_binary_products _
  have p (Z : C) : fusionFPDim ℂ (B.obj Z) = fusionFPDim ℂ Z :=
    fusionFPDim_map ℂ B (fun X Y => (Functor.Monoidal.μIso B X Y).symm)
      (Functor.Monoidal.εIso B).symm Z
  rw [← p H, ← p (E.supportedPart H).obj, fusionFPDim_iso ℂ (R.target_end a),
    fusionFPDim_iso ℂ R.lifted_end, end_product R.X R.F R.Y R.product,
    mul_div_cancel_left₀ _ (end_positive R.X).ne']

def IsEquivalence : Prop :=
  ∃ G : N ⟶ modulesOver R.B, Nonempty (R.G ≫ G ≅ 𝟙 (modulesOver R.B)) ∧
    Nonempty (G ≫ R.G ≅ 𝟙 N)

include a in
/-- Corollary 10.4 and the equivalence criterion of Proposition 10.3
for the actual functor between the two modules. -/
theorem corollary10_4 [Fintype (SimpleClass N.carrier)] [Nonempty (SimpleClass N.carrier)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := N.carrier))
    (d : N.carrier → ℝ) (hd : IsModuleFPDimension (C := C) ℂ d)
    (nd : Local.mass d = fusionGlobalFPDim (C := C) ℂ) :
    let q := Local.normalizedMass E N.semisimple d J
    q = fusionFPDim ℂ H / fusionFPDim ℂ (E.supportedPart H).obj ∧
    q = fusionFPDim ℂ (homObj R.F R.F) ∧ IsIntegral ℤ q ∧
    (q = 1 ↔ E.property H) ∧ (¬ E.property H → 2 ≤ q) ∧
    (q = 2 ↔ unitPlusInvolution (homObj R.F R.F)) ∧
    (R.IsEquivalence ↔ E.property H) := by
  obtain ⟨r,int,one,gap⟩ := Local.corollary10_4 E hd irr N.semisimple nd J a
  have eq := r.trans (R.index_eq a)
  refine ⟨r,eq,int,one,gap,?_,?_⟩
  · rw [eq, end_two]
  · exact (R.link.inverse_iff R.G).trans ((congrArg (· = 1) eq).to_iff.symm.trans one)

end Induction
end CatLib.Frobenius.Linking
