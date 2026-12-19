/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:09:50 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.SliceTranslations

/-! # The marked slice detects the dual of the middle category -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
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
open MixedRankOne.ExteriorAction Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D C] [LinearModuleCategory D C k]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q C U)


omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [i.Additive]
    [IsTensorFunctor k i] [LinearModuleCategory A M k] [LinearModuleCategory B N k] in
def markedSlice (j : letI := RestrictAction.action i N; (slice T).LeftLinear A) :
    letI := RestrictAction.action i N
    RightExactModuleFunctor A M N k := by
  letI := RestrictAction.action i N
  exact ⟨{ toFunctor := slice T, linear := j },T.tensor.property.2 _⟩

include S in
/-- An endofunctor is determined on the unit slice, with its full
A-module structure. Every right exact A-linear functor extends. -/
theorem marked_orbit [i.Full] (h : IsExact i T)
    (ta : TransitiveAction A M) (m : ∃ x : M, ¬ IsZero x)
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x))
    (P : C ⥤ ModuleFunctor B N N) [P.Monoidal]
    (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)
    (u : P ⋙ ModuleFunctor.forget ⋙ (Functor.whiskeringLeft M N N).obj (slice T) ≅
      Functor.curry.obj T.tensor.obj) :
    letI := RestrictAction.action i N
    (unmopFunctor _ ⋙ RestrictAction.restrictionExact i N N k ⋙
      precompose N (markedSlice (i := i) (T := T) lin)).IsEquivalence := by
  let := RingCategory.simpleUnit (C := C) k
  have e := (exterior_of_slice (i := i) (T := T) P lin u).extends_action
  have tb := e.transitive h.1 ta
  have en := ModuleWeight.exact k tb
  obtain ⟨n,hn⟩ := m
  obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) n).exists_epi_simple hn
  let := RestrictAction.action i N
  let I := markedSlice (i := i) (T := T) lin
  let R := RestrictAction.restriction i N N
  let W := P ⋙ R ⋙ ModuleFunctor.precompose I.obj N
  let y : W ⋙ ModuleFunctor.forget ≅ Functor.curry.obj T.tensor.obj := u
  let act := ofIso W y
  have v₀ := Functor.isoWhiskerRight u ((CategoryTheory.evaluation M N).obj s.rep)
  obtain ⟨j,jm,ja,jt,jf,v⟩ := translation_embedding c b P en (T := T) v₀
  obtain ⟨eu,lu,res,t,z,f,⟨fl⟩,⟨φ⟩⟩ := dualTranslations_model i b T S a
    (ModuleWeight.exact k ta) en act
  have ext : Extends j S := by
    refine ⟨?_,t.translate S⟩
    intro X x
    apply z
    let η := (RestrictAction.restriction i N N).mapIso (v X).some
    let δ := c.baseIso X x ≪≫ (ev X x).some.symm
    let Y := c.base.functor.obj X
    let d := (ModuleFunctor.postcompose (R.obj (P.obj Y)) M).mapIso (familyIso W y x).symm
    let r := RestrictAction.compIso i (P.obj x) (P.obj Y) ≪≫
      R.mapIso (Functor.Monoidal.μIso P x Y)
    exact ⟨(ModuleFunctor.precompose (act.inclusion.obj x).obj N).mapIso η ≪≫
      d ≪≫ ModuleFunctor.compAssoc I.obj _ _ ≪≫
      (ModuleFunctor.precompose I.obj N).mapIso r ≪≫ familyIso W y (x ⊗ Y) ≪≫ (rightExactModuleFunctor A M N k).ι.mapIso (act.inclusion.mapIso δ)⟩

  have tc := FiniteFactorization.regular_transitive (D := C) k
  have td := c.transitive (ModuleWeight.exact k tc) ev
  let := c.regular_equivalence ev
  have tu := res.transitive ext (ModuleWeight.exact k ta) en
  have nz : ∃ y : N, ¬ IsZero y := ⟨_,slice_nonzero (T := T) hn⟩
  let x := (slice S).obj (𝟙_ C)
  have orb : (actionRight E x).IsEquivalence := by
    refine ext.regular_orbit td tu (𝟙_ C) (Simple.not_isZero _) ?_
    rw [b.dimension tb nz,c.dimension tc ⟨𝟙_ C,Simple.not_isZero _⟩,a.dimension ta ⟨n,hn⟩,
      (e.dimension ta tb ⟨n,hn⟩).2.mp h.2,mul_comm]
  let := b.monoidal
  let := RestrictAction.action (b.equiv.functor ⋙ dualTensorFunctor k i N)
    (RightExactModuleFunctor A M N k)
  let r := (rightExactModuleFunctor A N N k).ι.mapIso (RestrictAction.restrictionUnitIso i N k)
  let δ : f.functor.obj x ≅ I := φ.app (𝟙_ C) ≪≫ ObjectProperty.isoMk _
    ((familyIso W y _).symm ≪≫ (ModuleFunctor.precompose I.obj N).mapIso
      (R.mapIso (Functor.Monoidal.εIso P).symm ≪≫ r.symm) ≪≫ ModuleFunctor.compId I.obj)
  let θ : actionRight E I ≅ actionRight E x ⋙ f.functor := NatIso.ofComponents
    (fun X => (actionLeft _ X).mapIso δ.symm ≪≫ μₗIso f.functor X x) (by
      intro X Y g
      dsimp
      rw [Category.assoc]
      change g ⊵ₗ I ≫ Y ⊴ₗ δ.inv ≫ μₗ f.functor Y x =
        X ⊴ₗ δ.inv ≫ μₗ f.functor X x ≫ f.functor.map (g ⊵ₗ x)
      rw [← μₗ_naturality_left f.functor g x,action_exchange_assoc])
  have h' : (actionRight E I).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso θ).mpr inferInstance
  let K := unmopFunctor _ ⋙ RestrictAction.restrictionExact i N N k ⋙ precompose N I
  let : (b.equiv.functor ⋙ K).IsEquivalence := h'
  exact Functor.isEquivalence_of_comp_left b.equiv.functor K

end CatLib.RelativeSequence
