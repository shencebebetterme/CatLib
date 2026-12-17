/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:32:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTraceAction
public import CatLib.TensorCategory.Module.AdjointLineator

/-! # The two restricted adjunctions as module adjunctions

The lineator of the right tensor adjoint is the mate of the opposite
lineator. Thus the two closed loops of §10 are composites of actual
morphisms in the module functor categories on both sides.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita
open scoped MonoidalLeftAction
attribute [local instance] blockFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] {u : Retract U (𝟙_ A)}
    {D : ObjectProperty (Block u u)} [D.IsMonoidal]
    {P Q : ObjectProperty A} {X Y : A}

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable (h : ∀ W, P W → Q (W ⊗ X)) (k : ∀ W, Q W → P (W ⊗ Y))

/-- The associator lineators are mates for the restricted tensor adjunction.
Consequently both its unit and its counit are module transformations. -/
theorem mate (p : Stable D P) (q : Stable D Q) (a : ExactPairing X Y) :
    letI := action p
    letI := action q
    let F := moduleTensor p q h
    let G := moduleTensor q p k
    ∀ (Z : D.FullSubcategory) (W : Q.FullSubcategory),
      F.toFunctor.map (μₗ G.toFunctor Z W) ≫ (adj h k a).counit.app (Z ⊙ₗ W) =
        δₗ F.toFunctor Z (G.toFunctor.obj W) ≫ Z ⊴ₗ (adj h k a).counit.app W := by
  let := action p
  let := action q
  intro F G Z W
  apply (cancel_epi (μₗ F.toFunctor Z (G.toFunctor.obj W))).mp
  rw [Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  apply Q.hom_ext
  change (α_ Z.obj.obj (W.obj ⊗ Y) X).inv ≫ (α_ Z.obj.obj W.obj Y).inv ▷ X ≫
      (𝟙 ((Z.obj.obj ⊗ W.obj) ⊗ Y)) ▷ X ≫ (α_ (Z.obj.obj ⊗ W.obj) Y X).hom ≫
        (Z.obj.obj ⊗ W.obj) ◁ a.evaluation' ≫ (ρ_ _).hom =
    Z.obj.obj ◁ ((𝟙 (W.obj ⊗ Y)) ▷ X ≫ (α_ W.obj Y X).hom ≫
      W.obj ◁ a.evaluation' ≫ (ρ_ _).hom)
  monoidal

/-- The coevaluation in the module functor category. -/
def moduleUnit (p : Stable D P) (q : Stable D Q) (a : ExactPairing X Y) :
    letI := action p
    letI := action q
    ModuleFunctor.id D.FullSubcategory P.FullSubcategory ⟶
      (moduleTensor p q h).comp (moduleTensor q p k) := by
  letI := action p
  letI := action q
  exact ModuleAdjunction.moduleUnit (P := moduleTensor p q h) (Q := moduleTensor q p k)
    (adj h k a) (mate h k p q a)

/-- The evaluation in the module functor category. -/
def moduleCounit (p : Stable D P) (q : Stable D Q) (a : ExactPairing X Y) :
    letI := action p
    letI := action q
    (moduleTensor q p k).comp (moduleTensor p q h) ⟶
      ModuleFunctor.id D.FullSubcategory Q.FullSubcategory := by
  letI := action p
  letI := action q
  exact ModuleAdjunction.moduleCounit (P := moduleTensor p q h) (Q := moduleTensor q p k)
    (adj h k a) (mate h k p q a)

/-- The acting category viewed as a monoidal subcategory of the diagonal block. -/
def actors (u : Retract U (𝟙_ A)) (E : ObjectProperty A) (_ : E U) :
    ObjectProperty (Block u u) := fun W => E W.obj

variable {E : ObjectProperty A} [ObjectProperty.TensorLE E E E] (hu : E U)

instance : (actors u E hu).IsMonoidal where
  prop_unit := hu
  prop_tensor X Y hx hy := ObjectProperty.prop_tensor (P₁ := E) (P₂ := E) (Q := E)
    (X₁ := X.obj) (X₂ := Y.obj) hx hy

variable {v : Retract V (𝟙_ A)} {J : A} (he : E ≤ block u u) (hj : block u v J)

omit [Simple U] in
include he in
theorem stable_left : Stable (actors u E hu) E where
  row W hw := (he W hw).1
  act Z _ hz hw := ObjectProperty.prop_tensor (P₁ := E) (X₁ := Z.obj) hz hw

omit [Simple U] in
include he hj in
theorem stable_orbit : Stable (actors u E hu) (orbit E J) where
  row W hw := (orbit_supported he hj W hw).1
  act Z _ hz hw := ObjectProperty.prop_tensor (P₁ := E) (X₁ := Z.obj) hz hw

/-- The two scalar identities in Theorem 1.4, now at the level of
module natural transformations. Both triangles are those of `adj`. -/
theorem module_trace_orbit [Simple V] [E.IsStableUnderRetracts]
    (he : E ≤ block u u) (hj : block u v J) (h : E (J ⊗ (Jᘁ : A)))
    (s : J ≅ (doubleDual A).obj J) :
    let p := stable_left hu he
    let q := stable_orbit hu he hj
    letI := action p
    letI := action q
    let a := HasRightDual.exact (X := J)
    let b := reversePairing s
    let f := forward E J
    let g := back h
    ∃ l r : ℂ,
      (moduleUnit f g p q a ≫ moduleCounit g f q p b).hom = l • 𝟙 (𝟭 E.FullSubcategory) ∧
      (moduleUnit g f q p b ≫ moduleCounit f g p q a).hom =
        r • 𝟙 (𝟭 (orbit E J).FullSubcategory) ∧
      l * r = blockNormOfIso ℂ u v s :=
  adj_trace (forward E J) (back h) u v (HasRightDual.exact (X := J)) (reversePairing s)
    (fun W hw => (he W hw).2) (fun K hk => (orbit_supported he hj K hk).2)

end CatLib.Frobenius.LocalTrace
