/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:33:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.VectorRestriction

/-! # Finite-dimensional extensions along generating pairings -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Classical
set_option maxHeartbeats 650000
universe l v
variable {k : Type l} [Field k] {A M N P : Type*}
    [Category* A] [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [MonoidalCategory A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N] [Abelian P] [Linear k P]
set_option backward.isDefEq.respectTransparency false
theorem finiteValues_of_epi (F : RightExactLinearFunctor k P (ModuleCat.{v} k))
    {p : P} {V : ModuleCat.{v} k} [Module.Finite k V] (g : V ⟶ F.obj.obj p)
    [Epi g] : Module.Finite k (F.obj.obj p) :=
  Module.Finite.of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp inferInstance)

variable (T : RightExactBalancedFunctor A M N P k)

/-- Finite values on the pairing extend to finite values everywhere
as soon as the pure tensors generate by quotients. -/
theorem vectorRestriction.of_universal
    [u : (relativeDeligneRestriction (ModuleCat.{v} k) k T).IsEquivalence]
    (gen : ∀ p, ∃ (m : M) (n : N) (f : T.obj.toFunctor.obj (m,n) ⟶ p), Epi f) :
    (vectorRestriction T).IsEquivalence where
  faithful := by
    constructor
    intro X Y f g h
    apply ObjectProperty.hom_ext
    apply (relativeDeligneRestriction (ModuleCat.{v} k) k T).map_injective
    exact congrArg (fun s => (finiteBalancedValues k A M N).ι.map s) h
  full := by
    constructor
    intro X Y f
    obtain ⟨g,h⟩ := (relativeDeligneRestriction (ModuleCat.{v} k) k T).map_surjective
      (X := X.obj) (Y := Y.obj) f.hom
    exact ⟨ObjectProperty.homMk g,ObjectProperty.hom_ext _ h⟩
  essSurj := by
    constructor
    intro H
    obtain ⟨F,⟨e⟩⟩ := u.essSurj.mem_essImage H.obj
    refine ⟨⟨F,?_⟩,⟨ObjectProperty.isoMk _ e⟩⟩
    intro p
    obtain ⟨m,n,f,hf⟩ := gen p
    let : PreservesFiniteColimits F.obj := F.property.1
    let E := (BalancedBifunctor.forget.mapIso
      ((rightExactBalanced A M N (ModuleCat.{v} k) k).ι.mapIso e)).app (m,n)
    let : Module.Finite k (H.obj.obj.toFunctor.obj (m,n)) := H.property m n
    exact finiteValues_of_epi F (p := p) (V := H.obj.obj.toFunctor.obj (m,n))
      (E.inv ≫ F.obj.map f)
end CatLib
