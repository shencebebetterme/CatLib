/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:56:51 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TransposeAlong
public import CatLib.TensorCategory.RelativeSequence.TransposeLift

/-! # Recovering the kernel lift along an equivariant identity -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RestrictAction
open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {A D M B E N : Type*}
    [Category.{v} A] [Category.{v} D] [Category.{v} M]
    [Category.{v} B] [Category.{v} E] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k D]
    [FiniteTensorCategory k B] [FiniteTensorCategory k E]
    [Abelian M] [Linear k M] [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [Abelian N] [Linear k N] [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    [FiniteAbelianCategory k M]
    (a : DualModel k A M D) (b : DualModel k B N E)
    (ea : IsExactModuleAction A M)
    (ma : ∃ m : M, ¬ IsZero m) (nb : ∃ n : N, ¬ IsZero n)
    (i : A ⥤ B) [i.Monoidal] (j : D ⥤ E) [j.Monoidal]
    (J : M ⥤ N) (x : letI := action i N; J.LeftLinear A)
    (y : letI := a.evalAction; letI := b.evalAction; letI := action j N; J.LeftLinear D)
    [t : MonoidalLeftAction E N] [LinearModuleCategory E N k]
    (z : @Functor.LeftLinear N N _ _ (𝟭 N) E _ _ t b.evalAction)
    (y' : letI := a.evalAction; letI := action j N; J.LeftLinear D)
    (r : rightExactLinear k M N J)
set_option quotPrecheck false
local notation "v₁" => (letI := action i N; letI := x; μₗ (C := A) J)
local notation "v₂" => (letI := a.evalAction; letI := b.evalAction; letI := action j N; letI := y; μₗ (C := D) J)
local notation "P" => a.equiv.functor
local notation "Q" => b.equiv.functor
local notation "P'" => (a.transpose ea ma).equiv.functor
local notation "Q'" => (b.transposeAlong z nb).equiv.functor
local notation "Y" => (letI := a.evalAction; letI := action j N;
  (⟨{toFunctor := J, linear := y'},r⟩ : RightExactModuleFunctor D M N k))
local notation "R" => orbit j (Y)
local notation "L" => lift j (Y)
local notation "U" => (P).obj
local notation "V" => ((j ⋙ (Q)).obj)

local notation "v₃" => (letI := a.evalAction; letI := action j N; letI := y'; μₗ (C := D) J)
local notation "w" => IdentityLineator.iso t b.evalAction z

/-- The transposed embedding is again the distinguished lift, including
the specified comparison on the slice. -/
theorem transpose_lift_along (h : Interchange a b i j J x y)
    (q : ∀ d m, (w (j.obj d) (J.obj m)).hom ≫ v₃ d m = v₂ d m)
    (o : letI := a.evalAction; (R).IsEquivalence) :
    letI := a.evalAction
    letI := a.evalLinear ea
    letI := (a.transpose ea ma).monoidal
    letI := (b.transposeAlong z nb).monoidal
    letI := o
    ∃ z : i ⋙ (Q') ≅ (P') ⋙ (L), z.hom.IsMonoidal ∧
      ∀ c m, (z.hom.app c).unmop.hom.hom.app (J.obj m) ≫
        (atSlice j (Y) ((P').obj c) m).hom = v₁ c m := by
  let := a.evalAction
  let := a.evalLinear ea
  let := (a.transpose ea ma).monoidal
  let := (b.transposeAlong z nb).monoidal
  let := o
  let := action i N
  let := x
  let u (c : A) : J ⋙ ((Q').obj (i.obj c)).unmop.obj.toFunctor ≅
      ((P').obj c).unmop.obj.toFunctor ⋙ J :=
    NatIso.ofComponents (fun m => μₗIso J c m) (fun f => μₗ_naturality_right J c f)
  refine unique_over j (Y) (P') (i ⋙ (Q')) u ?_ ?_ ?_ ?_
  · let := action j N
    intro c d m
    change (μₗ ((Q').obj (i.obj c)).unmop.obj.toFunctor (j.obj d) (J.obj m) ≫
      i.obj c ⊴ₗ v₃ d m) ≫ v₁ c ((U d).unmop.obj.toFunctor.obj m) =
      j.obj d ⊴ₗ v₁ c m ≫ v₃ d (c ⊙ₗ m) ≫ J.map (δₗ (U d).unmop.obj.toFunctor c m)
    apply (cancel_epi (w (j.obj d) (i.obj c ⊙ₗ J.obj m)).hom).mp
    have n := @μₗ_naturality_right N N _ _ (𝟭 N) E _ _ t b.evalAction
      (@Functor.LeftLinear.toLaxLeftLinear N N _ _ _ E _ _ t b.evalAction z) (j.obj d)
      _ _ (v₁ c m)
    erw [← Category.assoc,← Category.assoc,DualModel.transposeAlong_map,
      Category.assoc,Category.assoc,← actionHomRight_comp_assoc,q,← Category.assoc (w _ _).hom,← n,Category.assoc
        (letI := b.evalAction; j.obj d ⊴ₗ v₁ c m),
      ← Category.assoc _ (v₃ _ _),q]
    rw [← Category.assoc]
    exact interchange_flip a b i j J x y h c d m
  · intro c c' f m
    exact μₗ_naturality_left J f m
  · intro m
    change ((((𝟙 _ ≫ 𝟙 _) ≫ (λₗ[B] (J.obj m)).inv) ≫ ε i ⊵ₗ J.obj m) ≫ μₗ J (𝟙_ A) m) =
      J.map (𝟙 _ ≫ (λₗ[A] m).inv)
    rw [Category.id_comp,Category.id_comp,Category.id_comp]
    exact μₗ_unitality_inv (C := A) J m
  · intro c d m
    change ((((𝟙 _ ≫ 𝟙 _) ≫ (αₗ (i.obj c) (i.obj d) (J.obj m)).inv) ≫ μ i c d ⊵ₗ J.obj m) ≫
      μₗ J (c ⊗ d) m) = i.obj c ⊴ₗ μₗ J d m ≫ μₗ J c (d ⊙ₗ m) ≫ J.map (𝟙 _ ≫ (αₗ c d m).inv)
    rw [Category.id_comp,Category.id_comp,Category.id_comp]
    exact (μₗ_associativity_inv J c d m).symm


end CatLib.ExtensionLift
