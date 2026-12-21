/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:38:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CartanTrace
public import CatLib.CategoryTheory.Abelian.ProjectiveEvaluation
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal

/-! # Symmetric traces on projective covers and maps from the identity to Yoneda probes -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveTrace
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]

open FiniteCopower ProjectiveEvaluation
attribute [local instance] Abelian.hasFiniteBiproducts
variable (P : SimpleProjectiveCovers C)
local notation "U" => 𝟙_ (RightExactLinearFunctor k C C)

/-- Intrinsic symmetric form on a basic family of projectives. A trace
on each cover identifies both Hom spaces by composition in the cover. -/
structure SymmetricForm where
  tr : ∀ i, (P.obj i ⟶ P.obj i) →ₗ[k] k
  cyclic : ∀ {i j} (f : P.obj i ⟶ P.obj j) (g : P.obj j ⟶ P.obj i),
    tr i (f ≫ g) = tr j (g ≫ f)
  duality : ∀ i X, (X ⟶ P.obj i) ≃ₗ[k] Module.Dual k (P.obj i ⟶ X)
  eval : ∀ i X (f : X ⟶ P.obj i) (g : P.obj i ⟶ X), duality i X f g = tr i (g ≫ f)

variable {k P} (T : SymmetricForm k P) (i : SimpleClass C)
local notation "Q" => SimpleProjectiveCovers.obj P i
local notation "Pr" => probe k (Q) (Q)

def evaluate : Pr ⟶ U := extend (F := 𝟙_ (RightExactLinearFunctor k C C)) (𝟙 (Q))

theorem column_evaluate (X : C) (v : Q ⟶ X) :
    ι k (Q ⟶ X) (Q) v ≫ (evaluate (k := k) (P := P) i).hom.app X = v := by
  change ι k (Q ⟶ X) (Q) v ≫ desc k (Linear.leftComp k X (𝟙 (Q))) = _
  rw [ι_desc]; exact id_comp v

def proj {X : C} (f : X ⟶ Q) : (Pr).obj.obj X ⟶ Q :=
  π k (Q ⟶ X) (Q) (T.duality i X f)

theorem proj_natural {X Y : C} (f : X ⟶ Y) (g : Y ⟶ Q) :
    (Pr).obj.map f ≫ proj T i g = proj T i (f ≫ g) := by
  let V := (linearCoyoneda k C).obj (Opposite.op (Q))
  let (x : C) : Module.Finite k (V.obj x) := inferInstanceAs (Module.Finite k (Q ⟶ x))
  apply FiniteCopower.hom_ext k
  intro v
  change ι k (V.obj X) (Q) v ≫ (ofFunctor k V (Q)).map f ≫ _ = _
  rw [ι_ofFunctor_map_assoc]
  change ι k (Q ⟶ Y) (Q) (v ≫ f) ≫ π k _ _ (T.duality i Y g) =
    ι k (Q ⟶ X) (Q) v ≫ π k _ _ (T.duality i X (f ≫ g))
  rw [pair,pair,T.eval,T.eval,assoc]

theorem proj_ext {X Y : C} {r s : X ⟶ (Pr).obj.obj Y}
    (h : ∀ f : Y ⟶ Q, r ≫ proj T i f = s ≫ proj T i f) : r = s := by
  let B := Module.finBasis k (Q ⟶ Y)
  have e (j : Fin (Module.finrank k (Q ⟶ Y))) :
      r ≫ π k (Q ⟶ Y) (Q) (B.coord j) = s ≫ π k (Q ⟶ Y) (Q) (B.coord j) := by
    obtain ⟨f,hf⟩ := (T.duality i Y).surjective (B.coord j)
    rw [← hf]; exact h f
  have u : 𝟙 ((Pr).obj.obj Y) = _ := (total k (Q ⟶ Y) (Q) B).symm
  rw [← comp_id r,← comp_id s,u,Preadditive.comp_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← assoc,← assoc,e]

def coevaluation (X : C) : X ⟶ (Pr).obj.obj X :=
  let B := Module.finBasis k (Q ⟶ X)
  ∑ j, (T.duality i X).symm (B.coord j) ≫ ι k (Q ⟶ X) (Q) (B j)

theorem coevaluation_proj {X : C} (f : X ⟶ Q) : coevaluation T i X ≫ proj T i f = f := by
  let B := Module.finBasis k (Q ⟶ X)
  unfold coevaluation proj
  simp only [Preadditive.sum_comp,assoc,pair,Linear.comp_smul,comp_id]
  apply (T.duality i X).injective
  simp only [map_sum,map_smul,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  change (∑ j, T.duality i X f (B j) • B.coord j) v = _
  rw [LinearMap.sum_apply]
  calc
    _ = (T.duality i X f) (∑ j, B.coord j v • B j) := by
      simp only [map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm]
    _ = _ := congrArg _ (B.sum_repr v)

/-- The natural transformation associated to the identity on the cover. -/
def coevaluate : U ⟶ Pr := ObjectProperty.homMk {
  app := coevaluation T i
  naturality := by
    intro X Y f
    apply proj_ext T i
    intro g
    change (f ≫ coevaluation T i Y) ≫ _ = _
    rw [assoc,coevaluation_proj,assoc,proj_natural]
    exact (coevaluation_proj T i (f ≫ g)).symm }

/-- Every map from the identity to a probe is controlled by a single
endomorphism of the corresponding cover. -/
def residue (q : U ⟶ Pr) : Q ⟶ Q := q.hom.app (Q) ≫ proj T i (𝟙 (Q))

theorem residue_coevaluate : residue T i (coevaluate T i) = 𝟙 (Q) :=
  coevaluation_proj T i _

theorem component (q : U ⟶ Pr) {X : C} (f : X ⟶ Q) :
    q.hom.app X ≫ proj T i f = f ≫ residue T i q := by
  have e : f ≫ q.hom.app (Q) = q.hom.app X ≫ (Pr).obj.map f := q.hom.naturality f
  rw [residue,← assoc,e,assoc,proj_natural,comp_id]

end CatLib.ProjectiveTrace
