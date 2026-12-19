/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:34:04 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.VectorRecognition
public import CatLib.TensorCategory.Module.VectorExtension

/-! # Exactness detected by a single finite vector space test -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)
open BalancedBifunctor

set_option backward.isDefEq.respectTransparency false

/-- The dual of the induction pairing detects exactness. This is the
finite vector space formulation of the comparison in Theorem 3.6. -/
theorem exact_iff_vector [i.Full] (e : Extends i T) (ex : IsExactModuleAction A M)
    (ind : IsIndecomposableModuleCategory k A M) (nz : ∃ m : M, ¬ IsZero m) :
    IsExact i T ↔ VectorTest i T lin := by
  let := RestrictAction.right i B
  have ta := ind.transitive k ex
  constructor
  · rintro ⟨dom,h⟩
    have tr := e.transitive dom ta
    let R := induction i T lin ((e.normal_iff nz).mp h) tr nz
    let : (relativeDeligneRestriction (ModuleCat.{v} k) k (pairing i T lin)).IsEquivalence :=
      R.universal (ModuleCat.{v} k)
    apply vectorRestriction.of_universal (pairing i T lin)
    obtain ⟨m,hm⟩ := nz
    have gen := (generator_iff_composition_factors k (ModuleWeight.exact k tr)
      ((slice T).obj m)).mpr (fun j => tr _ (slice_nonzero hm) j.rep)
    intro p
    obtain ⟨X,f,ep⟩ := gen p
    exact ⟨X,m,f,ep⟩
  · intro test
    let : (vectorRestriction (pairing i T lin)).IsEquivalence := test
    have tr := transitive_of_detection i T lin e ta
      (fun f => vectorRestriction.detects_zero (pairing i T lin) f)
    exact ⟨surjective i T lin ta tr nz,(e.normal_iff nz).mpr (closed_of_vector i T lin ex test)⟩

end RelativeSequence
end CatLib
