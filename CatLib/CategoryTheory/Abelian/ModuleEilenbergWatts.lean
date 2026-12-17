/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:37:52 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TensorPresentation
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-! # Eilenberg–Watts on all modules

C. E. Watts, *Intrinsic characterizations of some additive functors* (1960).
For a left adjoint out of modules, transport a balanced family across the
adjunction and evaluate at `1`. The special adjoint functor theorem supplies
the adjunction for any cocontinuous functor. There is no Noetherian or finite
generation hypothesis on the ring or the modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory Limits
universe u

variable {R : Type u} [Ring R] {D : Type*} [Category.{u} D] [Abelian D]
  (F : ModuleCat.{u} R ⥤ D) [F.Additive]

local notation "P" => ModuleCat.of R R

/-- The map determined by the element `x` sends `r ↦ r • x`. -/
def element {X : ModuleCat.{u} R} (x : X) : P ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)

@[simp] theorem element_apply {X : ModuleCat.{u} R} (x : X) (a : R) :
    element x a = a • x := rfl

/-- Balanced families on the regular module extend uniquely to the image of
each module. Under the adjunction the extension sends `x ↦ b(x)♯(1)`. -/
theorem existsUnique_desc {G : D ⥤ ModuleCat.{u} R} (adj : F ⊣ G)
    {X : ModuleCat.{u} R} {Y : D} (b : (P ⟶ X) →+ (F.obj P ⟶ Y))
    (hb : ∀ (a : P ⟶ P) (x : P ⟶ X), b (a ≫ x) = F.map a ≫ b x) :
    ∃! g : F.obj X ⟶ Y, ∀ x : P ⟶ X, F.map x ≫ g = b x := by
  let t (x : X) := adj.homEquiv P Y (b (element x)) (1 : R)
  have eval (f : P ⟶ X) (r : R) : t (f r) = adj.homEquiv P Y (b f) r := by
    have e : element (f r) = element (X := P) r ≫ f := by
      refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      exact (map_smul f.hom a r).symm
    dsimp only [t]
    rw [e, hb, adj.homEquiv_naturality_left]
    change adj.homEquiv P Y (b f) ((1 : R) • r) = _
    rw [one_smul]
  let s : X ⟶ G.obj Y := ModuleCat.ofHom {
    toFun := t
    map_add' x y := by
      have e : element (x + y) = element x + element y := by
        refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
        exact smul_add a x y
      dsimp only [t]
      rw [e, map_add, adj.homAddEquiv_add]
      rfl
    map_smul' r x := by
      change t (element x r) = r • t x
      rw [eval]
      exact (congrArg (adj.homEquiv P Y (b (element x))) (mul_one r).symm).trans
        (map_smul (adj.homEquiv P Y (b (element x))).hom r (1 : R)) }
  refine ⟨(adj.homEquiv X Y).symm s, fun f => ?_, fun g hg => ?_⟩
  · apply (adj.homEquiv P Y).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    exact eval f r
  · apply (adj.homEquiv X Y).injective
    rw [Equiv.apply_symm_apply]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h := congrArg (adj.homEquiv P Y) (hg (element x))
    rw [adj.homEquiv_naturality_left] at h
    have h' := congrArg (fun u : P ⟶ G.obj Y => u (1 : R)) h
    change adj.homEquiv X Y g ((1 : R) • x) = t x at h'
    rw [one_smul] at h'
    exact h'

/-- The coefficient object is `F(R)` with right action by images of right
multiplications. The pure tensor indexed by `x : X` is `F(element x)`. -/
def presentation [PreservesColimitsOfSize.{u,u} F] : TensorPresentation P F := by
  have := isLeftAdjoint_of_preservesColimits_of_isSeparating.{u} (ModuleCat.isSeparator R) F
  exact {
    V := F.obj P
    action := TensorPresentation.mapAction P F
    pair _ := F.mapAddHom
    balance _ a x := F.map_comp a x
    naturality x f := F.map_comp x f
    universal b hb := existsUnique_desc F (Adjunction.ofIsLeftAdjoint F) b hb }

/-- Watts's direct-sum formulation. A right-exact additive functor preserving
arbitrary direct sums is naturally tensoring with `F(R)` over `End(R)ᵐᵒᵖ ≃ R`. -/
def ofRightExact [PreservesFiniteColimits F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] : TensorPresentation P F :=
  letI : PreservesColimitsOfSize.{u,u} F :=
    preservesColimits_of_preservesCoequalizers_and_coproducts F
  presentation F

end CatLib.ModuleEilenbergWatts
