/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:25:19 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ForwardDiagram
public import CatLib.TensorCategory.Module.ArrowComparison

/-! # Comparison of the two arrows in the forward factorization -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.Extension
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
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q D : Type*} [Category.{v} Q] [Category.{v} D]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    (a : DualModel k A M Q) (c : DualModel k C C D)
    {X Y : Extension A T}

open FiniteFactorization
set_option quotPrecheck false
local notation "I" => markedSlice (i := X.inclusion) (T := T) X.marking
local notation "R" => ExtensionLift.orbit X.inclusion (I)
local notation "L" => ExtensionLift.lift X.inclusion (I)
local notation "V" => ModuleFunctor.regularDualEquivalence k C
local notation "Z₀" => c.equiv.functor ⋙ (V).inverse ⋙ doubleDualAction k Cᴹᵒᵖ N

local notation "I'" => markedSlice (i := Y.inclusion) (T := T) Y.marking
local notation "L'" => ExtensionLift.lift Y.inclusion (I')

omit [FiniteAbelianCategory k M] in
/-- A comparison of extensions gives a comparison of both embeddings
in the opposite direction, for any two choices of forward diagrams. -/
theorem IsForward.compare {Z W : Diagram k D Q}
    (h : X.Equivalent Y) (s : IsForward a c X Z) (t : IsForward a c Y W) :
    W.Equivalent Z := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := Y.linear
  let := RestrictAction.action Y.quotient N
  let := RestrictAction.linear_of_endofunctors Y.quotient
  let := a.monoidal
  let := c.monoidal
  let : (V).inverse.Monoidal := (V).inverseMonoidal
  obtain ⟨H,hm,hl,he,p,q,pm,qm,sq⟩ := h
  obtain ⟨b,r,e,f,em,fm⟩ := s
  obtain ⟨b',r',e',f',em',fm'⟩ := t
  let := b.monoidal
  let := b'.monoidal
  let := b.linear
  let := b'.linear
  let : b.equiv.inverse.Monoidal := b.equiv.inverseMonoidal
  let : q.symm.hom.IsMonoidal := inferInstanceAs q.inv.IsMonoidal
  let F := X.quotient
  let G := Y.quotient
  let T' := RestrictAction.triangleDual F G H q.symm N k
  have tri : T'.IsEquivalence :=
    RestrictAction.triangleDual_equivalence F G H q.symm N k
  have tl : T'.Linear k := by
    constructor
    intro P Q' g u
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl
  let U := b'.equiv.functor ⋙ T' ⋙ b.equiv.inverse
  have w (a : A) (m : M) : q.inv.app (X.inclusion.obj a) ⊵ₗ (slice T).obj m ≫
      (X.constraint a m).hom =
      G.map (p.hom.app a) ⊵ₗ (slice T).obj m ≫ (Y.constraint a m).hom := by
    apply (cancel_epi (q.hom.app (X.inclusion.obj a) ⊵ₗ (slice T).obj m)).mp
    rw [← Category.assoc,← comp_actionHomLeft,q.hom_inv_id_app,id_actionHomLeft,Category.id_comp]
    exact (sq a m).symm
  obtain ⟨d,dm⟩ := ExtensionLift.square F G H q.symm X.inclusion Y.inclusion p
    (slice T) X.marking Y.marking (T.tensor.property.2 _) w r r'
  let K := a.equiv.functor
  let B := (Z₀)
  let u : (K ⋙ (L')) ⋙ T' ≅ K ⋙ (L) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K d
  let : u.hom.IsMonoidal := by
    simp only [u,Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  let δ := RestrictAction.triangleDualIso F G H q.symm N k
  let : δ.hom.IsMonoidal := RestrictAction.triangleDualIso_monoidal F G H q.symm N k
  let v : (B ⋙ dualTensorFunctor k G N) ⋙ T' ≅ B ⋙ dualTensorFunctor k F N :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft B δ
  let : v.hom.IsMonoidal := by
    simp only [v,Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  obtain ⟨l,lm⟩ := ExtensionLift.compare_arrow b'.equiv b.equiv W.first Z.first
    (K ⋙ (L')) (K ⋙ (L)) T' e' e u
  obtain ⟨n,nm⟩ := ExtensionLift.compare_arrow b'.equiv b.equiv W.second Z.second
    (B ⋙ dualTensorFunctor k G N) (B ⋙ dualTensorFunctor k F N) T' f' f v
  exact ⟨U,inferInstance,inferInstance,inferInstance,l,n,lm,nm⟩

end CatLib.RelativeSequence.Extension
