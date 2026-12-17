/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:22:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleFunctorCategory
public import CatLib.TensorCategory.Module.FiniteModules

/-! # Bimodule presentation of the dual category

Over a rigid linear abelian monoidal category, evaluation at the regular module gives
`Fun_C(C_A,C_B) ≌ {}_A C_B`. Its inverse acts on modules by
relative tensor product. See EGNO, *Tensor Categories*, Proposition 7.11.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
open Functor.LaxLeftLinear tensorByBimodule
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace ModuleFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : Mon C}

/-- An equivariant transformation `t` acts on the representing bimodules by `t_A`. -/
def evaluateAlgebra (A B : Mon C) : ModuleFunctor C (RightModules A.X) (RightModules B.X) ⥤ Bimod A B where
  obj F := F.representingBimodule
  map {F G} t := {
    hom := (t.hom.app (RightModules.regular A.X)).f
    right_act_hom := (t.hom.app (RightModules.regular A.X)).h.symm
    left_act_hom := by
      let R := Bimodule.right (Bimod.regular A)
      have h : (μₗ F.toFunctor A.X R ≫ F.toFunctor.map γ[A.X,R]) ≫ t.hom.app R =
          A.X ⊴ₗ t.hom.app R ≫ μₗ G.toFunctor A.X R ≫ G.toFunctor.map γ[A.X,R] := by
        rw [Category.assoc, t.hom.naturality, ← Category.assoc, t.comm, Category.assoc]
      have w := congrArg Monad.Algebra.Hom.f h
      change _ = (𝟙 A.X ⊗ₘ _) ≫ _ at w
      rw [id_tensorHom] at w
      exact w }

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Evaluating tensor by `P` on `A_A` gives the bimodule unitor `A ⊗_A P ≅ P`. -/
def evaluateTensorIso (P : Bimod A B) : (moduleFunctor P).representingBimodule ≅ P := by
  let R := RightModules.regular A.X
  let e := Bimodule.rightIso (Bimod.leftUnitorBimod P)
  refine Bimodule.isoOfRightIso e ?_
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (A.X ◁ π P R)).mp
  change _ ≫ ((underlyingLineator P R A.X).hom ≫ ((tensorByBimodule P).map (RightModules.actionMap R)).f) ≫
    e.hom.f = _ ≫ (𝟙 A.X ⊗ₘ e.hom.f) ≫ P.actLeft
  have q : π P R ≫ e.hom.f = P.actLeft := coequalizer.π_desc ..
  rw [Category.assoc, π_lineator_assoc, π_map_assoc, id_tensorHom, ← whiskerLeft_comp_assoc, q]
  change (α_ A.X A.X P.X).inv ≫ μ[A.X] ▷ P.X ≫ P.actLeft = _
  rw [P.left_assoc, Iso.inv_hom_id_assoc]

@[reassoc] theorem π_evaluateTensorIso (P : Bimod A B) :
    π P (RightModules.regular A.X) ≫ (evaluateTensorIso P).hom.hom = P.actLeft :=
  coequalizer.π_desc ..

end ModuleFunctor

namespace tensorByBimodule
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {A B : Mon C}

instance (P : Bimod A B) : PreservesFiniteColimits (tensorByBimodule P) where
  preservesFiniteColimits _ := inferInstance

instance (P : Bimod A B) : (tensorByBimodule P).Linear k where
  map_smul {M N} f r := by
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (π P M)).mp
    change _ ≫ ((tensorByBimodule P).map (r • f)).f = _ ≫ (r • ((tensorByBimodule P).map f).f)
    rw [π_map, Linear.comp_smul, π_map]
    change (r • f.f) ▷ P.X ≫ _ = _
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- The functor `P ↦ (− ⊗_A P)` takes values in right-exact linear module functors. -/
def exactRepresentation (A B : Mon C) :
    Bimod A B ⥤ RightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k :=
  (rightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k).lift (representation A B) fun P =>
    ⟨inferInstanceAs (PreservesFiniteColimits (tensorByBimodule P)),
     inferInstanceAs ((tensorByBimodule P).Linear k)⟩

open ModuleFunctor

/-- Internal Eilenberg–Watts. Right-exact linear module functors `C_A → C_B`
are equivalent to `(A,B)`-bimodules, by `F ↦ F(A_A)`. -/
def bimoduleEquivalence (A B : Mon C) :
    Bimod A B ≌ RightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k := by
  let T := exactRepresentation k A B
  let E := (rightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k).ι ⋙ evaluateAlgebra A B
  let u : T ⋙ E ≅ 𝟭 _ := NatIso.ofComponents (fun P => evaluateTensorIso P) (by
    intro P Q b
    apply Bimod.hom_ext
    let R := RightModules.regular A.X
    apply (cancel_epi (π P R)).mp
    change _ ≫ (mapApp b R).f ≫ (evaluateTensorIso Q).hom.hom = _ ≫ (evaluateTensorIso P).hom.hom ≫ b.hom
    rw [π_mapApp_assoc, π_evaluateTensorIso, π_evaluateTensorIso_assoc]
    exact b.left_act_hom.symm)
  let c (F : RightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k) : T.obj (E.obj F) ≅ F := by
    let : PreservesFiniteColimits F.obj.toFunctor := F.property.1
    exact ObjectProperty.isoMk _ F.obj.eilenbergWatts
  refine CategoryTheory.Equivalence.mk T E u.symm (NatIso.ofComponents c ?_)
  intro F G a
  let : PreservesFiniteColimits F.obj.toFunctor := F.property.1
  let : PreservesFiniteColimits G.obj.toFunctor := G.property.1
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext M
  apply (cancel_epi (π (E.obj F) M)).mp
  change _ ≫ (mapApp (E.map a) M).f ≫ (G.obj.eilenbergWattsApp M).hom.f =
    _ ≫ (F.obj.eilenbergWattsApp M).hom.f ≫ (a.hom.hom.app M).f
  rw [π_mapApp_assoc]
  let R := RightModules.regular A.X
  have h := a.hom.comm M.A R
  have w : (M.A ⊴ₗ a.hom.hom.app R) ≫ quotient (E.obj G) M ≫ (G.obj.eilenbergWattsApp M).hom =
      quotient (E.obj F) M ≫ (F.obj.eilenbergWattsApp M).hom ≫ a.hom.hom.app M := by
    erw [quotient_eilenbergWattsApp G.obj M, quotient_eilenbergWattsApp_assoc F.obj M]
    erw [← reassoc_of% h, ← a.hom.hom.naturality]
  have w' := congrArg Monad.Algebra.Hom.f w
  change (𝟙 M.A ⊗ₘ _) ≫ _ = _ at w'
  rw [id_tensorHom] at w'
  exact w'

end tensorByBimodule
end CatLib
