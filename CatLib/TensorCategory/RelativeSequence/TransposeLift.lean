/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:41:18 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Transpose
public import CatLib.TensorCategory.Module.ExtensionUniqueness

/-! # Transposition of compatible kernel markings -/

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
    [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    (a : DualModel k A M D) (b : DualModel k B N E)
    (ea : IsExactModuleAction A M) (eb : IsExactModuleAction B N)
    (ma : ∃ m : M, ¬ IsZero m) (nb : ∃ n : N, ¬ IsZero n)
    (i : A ⥤ B) [i.Monoidal] (j : D ⥤ E) [j.Monoidal]
    (J : M ⥤ N) (x : letI := action i N; J.LeftLinear A)
    (y : letI := a.evalAction; letI := b.evalAction; letI := action j N; J.LeftLinear D)
    (r : rightExactLinear k M N J)
set_option quotPrecheck false
local notation "v₁" => (letI := action i N; letI := x; μₗ (C := A) J)
local notation "v₂" => (letI := a.evalAction; letI := b.evalAction; letI := action j N; letI := y; μₗ (C := D) J)
local notation "P" => a.equiv.functor
local notation "Q" => b.equiv.functor
local notation "P'" => (a.transpose ea ma).equiv.functor
local notation "Q'" => (b.transpose eb nb).equiv.functor
local notation "Y" => (letI := a.evalAction; letI := b.evalAction; letI := action j N;
  (⟨{toFunctor := J, linear := y},r⟩ : RightExactModuleFunctor D M N k))
local notation "X₀" => (letI := action i N;
  (⟨{toFunctor := J, linear := x},r⟩ : RightExactModuleFunctor A M N k))
local notation "R" => orbit j (Y)
local notation "L" => lift j (Y)
local notation "U" => (P).obj
local notation "V" => ((j ⋙ (Q)).obj)

/-- Interchange of the two markings on the slice, written in the
direction of the original action. -/
def Interchange : Prop :=
  ∀ d c m, (μₗ (V d).unmop.obj.toFunctor (i.obj c) (J.obj m) ≫
    (V d).unmop.obj.toFunctor.map (v₁ c m)) ≫ v₂ d (c ⊙ₗ m) =
    i.obj c ⊴ₗ v₂ d m ≫ v₁ c ((U d).unmop.obj.toFunctor.obj m) ≫
      J.map (μₗ (U d).unmop.obj.toFunctor c m)

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem interchange_flip (h : Interchange a b i j J x y) (c : A) (d : D) (m : M) :
    (δₗ (V d).unmop.obj.toFunctor (i.obj c) (J.obj m) ≫
      i.obj c ⊴ₗ v₂ d m) ≫ v₁ c ((U d).unmop.obj.toFunctor.obj m) =
    (V d).unmop.obj.toFunctor.map (v₁ c m) ≫ v₂ d (c ⊙ₗ m) ≫
      J.map (δₗ (U d).unmop.obj.toFunctor c m) := by
  apply (cancel_epi (μₗ (V d).unmop.obj.toFunctor (i.obj c) (J.obj m))).mp
  rw [← Category.assoc,← Category.assoc,μₗ_comp_δₗ,Category.id_comp,
    ← Category.assoc,← Category.assoc,h d c m,Category.assoc,Category.assoc,
    ← J.map_comp,μₗ_comp_δₗ,CategoryTheory.Functor.map_id,Category.comp_id]

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
/-- The module naturality of the lift comparison is precisely the
interchange needed to transpose it. -/
theorem interchange_of_lift [o : (orbit i (X₀)).IsEquivalence]
    (e : j ⋙ (Q) ≅ (P) ⋙ lift i (X₀))
    (h : ∀ d m, v₂ d m = (e.hom.app d).unmop.hom.hom.app (J.obj m) ≫
      (atSlice i (X₀) (U d) m).hom) :
    Interchange a b i j J x y := by
  let := action i N
  intro d c m
  rw [h,h]
  exact (( (orbit i (X₀)).map (e.hom.app d) ≫
    (comparison i (X₀)).hom.app (U d)).hom.comm c m)

/-- The transposed embedding is again the distinguished lift, including
the specified comparison on the slice. -/
theorem transpose_lift (h : Interchange a b i j J x y)
    (o : letI := a.evalAction; letI := b.evalAction; (R).IsEquivalence) :
    letI := a.evalAction
    letI := b.evalAction
    letI := a.evalLinear ea
    letI := b.evalLinear eb
    letI := (a.transpose ea ma).monoidal
    letI := (b.transpose eb nb).monoidal
    letI := o
    ∃ z : i ⋙ (Q') ≅ (P') ⋙ (L), z.hom.IsMonoidal ∧
      ∀ c m, (z.hom.app c).unmop.hom.hom.app (J.obj m) ≫
        (atSlice j (Y) ((P').obj c) m).hom = v₁ c m := by
  let := a.evalAction
  let := b.evalAction
  let := a.evalLinear ea
  let := b.evalLinear eb
  let := (a.transpose ea ma).monoidal
  let := (b.transpose eb nb).monoidal
  let := o
  let := action i N
  let := x
  let t (c : A) : J ⋙ ((Q').obj (i.obj c)).unmop.obj.toFunctor ≅
      ((P').obj c).unmop.obj.toFunctor ⋙ J :=
    NatIso.ofComponents (fun m => μₗIso J c m) (fun f => μₗ_naturality_right J c f)
  refine unique_over j (Y) (P') (i ⋙ (Q')) t ?_ ?_ ?_ ?_
  · let := action j N
    intro c d m
    exact interchange_flip a b i j J x y h c d m
  · intro c c' f m
    exact μₗ_naturality_left J f m
  · intro m
    change (((𝟙 _ ≫ (λₗ[B] (J.obj m)).inv) ≫ ε i ⊵ₗ J.obj m) ≫ μₗ J (𝟙_ A) m) =
      J.map (𝟙 _ ≫ (λₗ[A] m).inv)
    rw [Category.id_comp,Category.id_comp]
    exact μₗ_unitality_inv (C := A) J m
  · intro c d m
    change (((𝟙 _ ≫ (αₗ (i.obj c) (i.obj d) (J.obj m)).inv) ≫ μ i c d ⊵ₗ J.obj m) ≫
      μₗ J (c ⊗ d) m) = i.obj c ⊴ₗ μₗ J d m ≫ μₗ J c (d ⊙ₗ m) ≫ J.map (𝟙 _ ≫ (αₗ c d m).inv)
    rw [Category.id_comp,Category.id_comp]
    exact (μₗ_associativity_inv J c d m).symm

end CatLib.ExtensionLift
