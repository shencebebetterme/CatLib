/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:20:26 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.MarkedProduct

/-! # Factorization by translations and extension across the marked slice -/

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
open scoped CategoryTheory.Prod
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
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q C U)


    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D)
    (P : C ⥤ ModuleFunctor B N N) [P.Monoidal]
    (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

set_option quotPrecheck false
local notation "I" => markedSlice (i := i) (T := T) lin
local notation "R" => ExtensionLift.orbit i (I)
local notation "L" => ExtensionLift.lift i (I)

include S in
/-- A factorization with the second arrow specified by extension of
A-endofunctors of the marked slice. -/
theorem marked_factors
    (ex : IsExactModuleAction A M)
    (u : P ⋙ ModuleFunctor.forget ⋙ (Functor.whiskeringLeft M N N).obj (slice T) ≅
      Functor.curry.obj T.tensor.obj)
    (j : D ⥤ E) [j.Monoidal] [j.Additive] [IsTensorFunctor k j] [j.Full]
    (v : ∀ X : D, Nonempty ((b.equiv.functor.obj (j.obj X)).unmop.obj ≅
      P.obj (c.base.functor.obj X)))
    (r : (R).IsEquivalence)
    (q : Q ⥤ E) [q.Monoidal]
    (z : q ⋙ b.equiv.functor ≅ a.equiv.functor ⋙ (L)) :
    ∃ (_ : q.Additive) (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q := by
  let := RestrictAction.action i N
  let := RestrictAction.linearOfTensorFunctor i N k
  let := a.linear
  let := b.linear
  let := b.monoidal
  let G := a.equiv.trans (unmopEquiv _)
  let : G.functor.Linear k := inferInstanceAs ((a.equiv.functor ⋙ unmopFunctor _).Linear k)
  let W := P ⋙ RestrictAction.restriction i N N ⋙ ModuleFunctor.precompose (I).obj N
  let y : W ⋙ ModuleFunctor.forget ≅ Functor.curry.obj T.tensor.obj := u
  let act := ofIso W y
  obtain ⟨f,fl,⟨φ⟩⟩ := act.comparison G S ex
  let K := RestrictAction.restrictionExact i N N k
  let g := b.equiv.trans (R).asEquivalence
  let : g.functor.Linear k := by
    change (b.equiv.functor ⋙ unmopFunctor _ ⋙ K ⋙ precompose N (I)).Linear k
    unfold K
    infer_instance
  let δ : (I) ≅ act.inclusion.obj (𝟙_ C) := by
    let L₀ := RestrictAction.restriction i N N
    let ρ := (rightExactModuleFunctor A N N k).ι.mapIso (RestrictAction.restrictionUnitIso i N k)
    exact ObjectProperty.isoMk _ ((ModuleFunctor.compId (I).obj).symm ≪≫
      (ModuleFunctor.precompose (I).obj N).mapIso
        (ρ ≪≫ L₀.mapIso (Functor.Monoidal.εIso P)) ≪≫ familyIso W y _)
  let d : q ⋙ g.functor ≅ G.functor ⋙ postcompose M (I) :=
    Functor.isoWhiskerRight z (R) ≪≫
      Functor.isoWhiskerLeft a.equiv.functor (ExtensionLift.comparison i (I))
  apply marked_product S c j q f g
  · let h : G.functor ⋙ postcompose M (I) ≅ Prod.sectL Q (𝟙_ C) ⋙ act.exterior G := by
      refine NatIso.ofComponents (fun X => (precompose N (G.functor.obj X)).mapIso δ) ?_
      intro X Y w
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change (I).obj.toFunctor.map ((G.functor.map w).hom.hom.app m) ≫
        δ.hom.hom.hom.app _ = δ.hom.hom.hom.app _ ≫
        ((act.exterior G).map (w ×ₘ 𝟙 _)).hom.hom.app m
      rw [act.exterior_map]
      exact δ.hom.hom.hom.naturality _
    exact d ≪≫ h ≪≫ Functor.isoWhiskerLeft (Prod.sectL Q (𝟙_ C)) φ.symm
  · intro X Y
    let J := (b.equiv.functor.obj (j.obj X)).unmop
    let Q' := (b.equiv.functor.obj (q.obj Y)).unmop
    let V₀ : K.obj (Q' ⊗ J) ≅ K.obj Q' ⊗ K.obj J :=
      ObjectProperty.isoMk _ (RestrictAction.compIso i Q'.obj J.obj).symm
    let V := (precompose N (I)).mapIso V₀
    let η : (precompose N (I)).obj (K.obj J) ≅ act.inclusion.obj (c.base.functor.obj X) :=
      ObjectProperty.isoMk _ ((ModuleFunctor.precompose (I).obj N).mapIso
        ((RestrictAction.restriction i N N).mapIso (v X).some) ≪≫ familyIso W y _)
    exact ⟨(R).mapIso (Functor.Monoidal.μIso b.equiv.functor (j.obj X) (q.obj Y)).symm ≪≫
      V ≪≫ (compAssoc (I) (K.obj Q') (K.obj J)).symm ≪≫
      (postcompose M (K.obj J)).mapIso (d.app Y) ≪≫
      compAssoc (G.functor.obj Y) (I) (K.obj J) ≪≫
      (precompose N (G.functor.obj Y)).mapIso η ≪≫ (φ.app (Y,c.base.functor.obj X)).symm⟩

end CatLib.RelativeSequence
