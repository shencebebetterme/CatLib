/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:46:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraDimension
public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.CategoryTheory.Abelian.DeligneHomTensor
public import CatLib.CategoryTheory.Monoidal.UnitSections

/-! # The canonical trace in a monoidal Deligne product (EGNO 7.21.5–6)

Write L and R for the two exterior inclusions. The hypothesis on the regular
action says that acting on the tensor unit by L(X) or R(X) gives X. For the
usual enveloping category, the second factor is the monoidal opposite of C
and its underlying category is canonically equivalent to C.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter Limits DeligneTensorProduct Functor.Monoidal
open scoped CategoryTheory.Prod
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] Abelian.hasFiniteBiproducts FiniteAbelianCategory.finite_simples Fintype.ofFinite

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C D E : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} E]
  [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
  (P : DeligneTensorProduct.{u,u+1} k C D E)

local notation "J" => P.tensor.obj
local notation "L" => Prod.sectL C (𝟙_ D) ⋙ J
local notation "R" => Prod.sectR (𝟙_ C) D ⋙ J

/-- Index the simple exterior products by actual simple isomorphism classes. -/
def exteriorLabels : SimpleClass C × SimpleClass D ≃ SimpleClass E :=
  (((labelEquiv k C).symm).prodCongr (labelEquiv k D).symm).trans
    (simpleEquiv (labelEquiv k C) (labelEquiv k D) (split_of_isAlgClosed C k)
      (split_of_isAlgClosed D k) (IsMultifusionCategory.semisimple (k := k))
      (IsMultifusionCategory.semisimple (k := k)) P)

/-- Each simple label is represented by the exterior product itself. -/
def exteriorLabelIso (i : SimpleClass C) (j : SimpleClass D) :
    (exteriorLabels k P (i,j)).rep ≅ (J).obj (i.rep, j.rep) :=
  simpleEquivRepIso (labelEquiv k C) (labelEquiv k D) (split_of_isAlgClosed C k)
    (split_of_isAlgClosed D k) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) P
    ((labelEquiv k C).symm i,(labelEquiv k D).symm j) ≪≫ (J).mapIso
      ((eqToIso (congrArg SimpleClass.rep ((labelEquiv k C).apply_symm_apply i))).prod
       (eqToIso (congrArg SimpleClass.rep ((labelEquiv k D).apply_symm_apply j))))

/-- An exterior product of two simple objects is simple. -/
theorem simple_exterior (X : C) (Y : D) [Simple X] [Simple Y] : Simple ((J).obj (X,Y)) :=
  Simple.of_iso ((exteriorLabelIso k P (SimpleClass.of X) (SimpleClass.of Y)) ≪≫
    (J).mapIso ((SimpleClass.repOfIso X).prod (SimpleClass.repOfIso Y))).symm

variable [hJ : P.tensor.obj.Monoidal] (r : C ≌ D)


/-- Labelling by the dual in the first factor and the corresponding object
in the second gives the two-index decomposition used in §7.21. -/
def diagonalLabels : SimpleClass C × SimpleClass C ≃ SimpleClass E :=
  (((fusionDualClass_involutive (C := C) k).toPerm _).prodCongr (SimpleClass.equivOfEquivalence r)).trans (exteriorLabels k P)

/-- Under the labelling, a pure pair splits as the tensor of the two sections. -/
def diagonalLabelIso (i j : SimpleClass C) :
    (diagonalLabels k P r (i,j)).rep ≅ (L).obj (i.repᘁ) ⊗ (R).obj (r.functor.obj j.rep) := by
  let := simple_rightDual k i.rep
  let d : (fusionDualClass k i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  exact exteriorLabelIso k P (fusionDualClass k i) (SimpleClass.mapEquivalence r.functor j) ≪≫
    (J).mapIso (d.prod (SimpleClass.mapRepIso r.functor j)) ≪≫
    (J).mapIso ((ρ_ (i.repᘁ : C)).symm.prod (λ_ (r.functor.obj j.rep)).symm) ≪≫
    (μIso J ((i.repᘁ : C),𝟙_ D) (𝟙_ C,r.functor.obj j.rep)).symm

/-- Transport a chosen representative's double-dual comparison to any simple. -/
def simpleLift (X : E) [Simple X] : X ≅ (doubleDual E).obj X := by
  let t := SimpleClass.repOfIso X
  exact t.symm ≪≫ simpleDoubleDualIso k (SimpleClass.of X) ≪≫ (doubleDual E).mapIso t

variable [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (φ : RightModules.dualRegular (endAlgebra h).X ≅ RightModules.regular (endAlgebra h).X)
  (e : ∀ X : C, P.tensor.obj.obj (X, 𝟙_ D) ⊙ₗ (𝟙_ C) ≅ X)
  (f : ∀ X : C, P.tensor.obj.obj (𝟙_ C, r.functor.obj X) ⊙ₗ (𝟙_ C) ≅ X)

include hJ h e f in
/-- The summands of the canonical algebra in exterior coordinates. -/
def exteriorDecomposition : A ≅ ⨁ fun i : SimpleClass C =>
    (L).obj (i.repᘁ) ⊗ (R).obj (r.functor.obj i.rep) := by
  let (i : SimpleClass C) : ExactPairing ((L).obj i.rep) ((L).obj (i.repᘁ)) := mapExactPairing L _ _
  exact diagonalDecomposition k h (Function.Embedding.refl (SimpleClass C))
    (fun i => (L).obj i.rep) (fun i => (L).obj (i.repᘁ))
    (fun i => (R).obj (r.functor.obj i.rep))
    (fun i => e i.rep) (fun i => f i.rep) (diagonalLabels k P r) (diagonalLabelIso k P r)

include e f in
/-- The scalar trace on the diagonal component of the canonical comparison
equals the squared norm of X in the original fusion category. -/
theorem exterior_component (i : SimpleClass C) (s : i.rep ≅ (doubleDual C).obj i.rep)
    (a : (L).obj (i.repᘁ) ⊗ (R).obj (r.functor.obj i.rep) ⟶ A)
    (b : A ⟶ (L).obj (i.repᘁ) ⊗ (R).obj (r.functor.obj i.rep)) (split : a ≫ b = 𝟙 _) :
    quantumDimension k (a ≫ (comparison k h φ).hom ≫ (doubleDual E).map b) =
      squaredNormOfIso k s := by
  let := FusionCategory.simpleUnit (C := C) k
  let := FusionCategory.simpleUnit (C := D) k
  let := simple_obj r.functor i.rep
  let : Simple ((L).obj i.rep) := simple_exterior k P i.rep (𝟙_ D)
  let : Simple ((R).obj (r.functor.obj i.rep)) := simple_exterior k P (𝟙_ C) _
  let : (L).Additive := P.tensor.additiveLeft _
  let : (L).Linear k := (P.tensor.property.1 _).2
  let rev := reversePairing s
  let : ExactPairing ((L).obj i.rep) ((L).obj (i.repᘁ)) := mapExactPairing L _ _
  let : ExactPairing ((L).obj (i.repᘁ)) ((L).obj i.rep) := mapExactPairing L _ _
  let Z := (R).obj (r.functor.obj i.rep)
  let : ExactPairing (Zᘁ : E) Z := reversePairing (simpleLift k Z)
  let lift := simpleLift k ((L).obj i.rep)
  exact (component k h φ (X := (L).obj i.rep) (Y := (L).obj (i.repᘁ))
    (Z := Z) (T := (Zᘁ : E)) (e i.rep) (f i.rep) lift a b split).trans
    (squaredNormOfIso_map k L s lift)

include e f in
/-- EGNO 7.21.6. The trace of the canonical self-duality followed by its
inverse dual equals the global categorical dimension of C. -/
theorem exterior_dimension (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    quantumDimension k (comparison k h φ).hom = categoricalDimOfIso k s := by
  classical
  let d := exteriorDecomposition k P r h e f
  rw [trace_decomposition k d]
  change (∑ i, _) = ∑ i, _
  apply Finset.sum_congr rfl
  intro i _
  exact exterior_component k P r h φ e f i (s i) _ _ (by simp)

end CatLib.CanonicalAlgebra
