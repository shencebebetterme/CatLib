/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:18:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeMixedSlice
public import CatLib.TensorCategory.Module.RestrictionSquare
public import CatLib.TensorCategory.RelativeSequence.InducedEmbedding

/-! # The induced embedding intertwines the mixed slice and dual evaluation -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
section
variable {k : Type v} [Field k] {A M L W : Type*}
    [Category.{v} A] [FiniteTensorCategory k A] [Category.{v} M] [Category.{v} L] [Category.{v} W]
    [Abelian M] [Linear k M] [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M] [MonoidalLeftAction A W]
    {V : DeligneTensorProduct.{v,v+1} k L M W}

local notation "R" => RightExactModuleFunctor A M W k

def ofFamilyIso (G : L ⥤ R)
    (e : G ⋙ (rightExactModuleFunctor A M W k).ι ⋙ ModuleFunctor.forget ≅
      Functor.curry.obj V.tensor.obj) :
    G ≅ (ofFamily (G ⋙ (rightExactModuleFunctor A M W k).ι) e).inclusion := by
  let H := (ofFamily (G ⋙ (rightExactModuleFunctor A M W k).ι) e).inclusion
  let b (l : L) : (G.obj l).obj.toFunctor ≅ (H.obj l).obj.toFunctor := e.app l
  have h (l : L) : IsModuleNatTrans A (b l).hom := by
    intro X m
    change μₗ (G.obj l).obj.toFunctor X m ≫ (e.app l).hom.app (X ⊙ₗ m) =
      X ⊴ₗ (e.app l).hom.app m ≫ X ⊴ₗ (e.app l).inv.app m ≫
        μₗ (G.obj l).obj.toFunctor X m ≫ (e.app l).hom.app (X ⊙ₗ m)
    rw [← actionHomRight_comp_assoc,Iso.hom_inv_id_app,actionHomRight_id,Category.id_comp]
  refine NatIso.ofComponents (fun l => ObjectProperty.isoMk _
    (ModuleFunctor.isoMk (b l) (h l) ((h l).inv (b l)))) ?_
  intro l r f
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  exact e.hom.naturality f

end

variable {k : Type v} [Field k] {C M : Type*} {N : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)
variable {L W : Type (v+1)} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)

variable {B : Type*} [Category.{v} B] [FiniteTensorCategory k B]
local notation "P" => base T V
set_option quotPrecheck false
local notation "Z" => (base T V).tensor.obj.toFunctor

variable
    {D E : Type*} [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (c : DualModel k C L D)

variable {A : Type*} [Category.{v} A] [FiniteTensorCategory k A]
    [MonoidalLeftAction A M] (i : A ⥤ B) [i.Monoidal]
local notation "R" => RightExactModuleFunctor A M W k

include c in
theorem mixed_lineator :
    letI := rightAction T
    letI := regularRight T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal],
    letI := RestrictAction.action F N
    letI := (base T V).firstAction F
    letI := (P).secondMonoidal F
    letI := c.monoidal
    ∀ [LinearModuleCategory B W k] (b : DualModel k B W E),
    letI := b.monoidal
    ∀ (j : D ⥤ E) [j.Monoidal]
      (z : j ⋙ b.equiv.functor ≅ c.equiv.functor ⋙ reversedFunctor ((P).secondLift F))
      [z.hom.IsMonoidal] (_ : letI := RestrictAction.action i N; (slice T).LeftLinear A),
    letI := RestrictAction.action i W
    letI := RestrictAction.action (b.equiv.functor ⋙ dualTensorFunctor k i W) R
    letI := RestrictAction.action j R
    letI := c.evalAction
    ∃ h : MixedRankOne.ExteriorAction A V, Nonempty (h.inclusion.LeftLinear D) := by
  let := rightAction T
  let := regularRight T
  intro F _
  let := RestrictAction.action F N
  let := (base T V).firstAction F
  let := (P).secondMonoidal F
  let := c.monoidal
  intro _ b
  let := b.monoidal
  intro j _ z _ s
  let := RestrictAction.action i N
  let := RestrictAction.action i W
  let I : ModuleFunctor A M N := { toFunctor := slice T, linear := s }
  let G := (P).mixedSlice F i I (T.tensor.property.2 (𝟙_ C))
  let H := dualTensorFunctor k i W
  let D' := reversedFunctor ((P).secondLift F)
  let J := b.equiv.functor
  let K := c.equiv.functor
  let q : j ⋙ (J ⋙ H) ≅ K ⋙ D' ⋙ H :=
    (Functor.associator j J H).symm ≪≫ Functor.isoWhiskerRight z H ≪≫ Functor.associator K D' H
  let : q.hom.IsMonoidal := inferInstanceAs
    (((Functor.associator j J H).inv ≫ Functor.whiskerRight z.hom H ≫
      (Functor.associator K D' H).hom).IsMonoidal)
  have e : Nonempty (G ⋙ (rightExactModuleFunctor A M W k).ι ⋙ ModuleFunctor.forget ≅
      Functor.curry.obj V.tensor.obj) := by
    refine ⟨NatIso.ofComponents (fun l => NatIso.ofComponents
      (fun m => (unitBase T V).app (l,m)) ?_) ?_⟩
    · rename_i l
      intro m n f
      exact (unitBase T V).hom.naturality (𝟙 l ×ₘ f)
    · intro x y f
      ext m
      have u := (unitBase T V).hom.naturality (f ×ₘ 𝟙 m)
      change (Z).map ((slice T).map (𝟙 m) ×ₘ f) ≫ _ = _ at u
      rw [CategoryTheory.Functor.map_id] at u
      exact u
  let := c.evalAction
  let := RestrictAction.action (J ⋙ H) R
  let := RestrictAction.action j R
  let d : G.LeftLinear D := by
    refine RestrictAction.square K (D' ⋙ H) j (J ⋙ H) q G ?_
    let := RestrictAction.action (D' ⋙ H) R
    let := RestrictAction.action K R
    let f : ModuleFunctor (DualModuleCategory C L k) L R :=
      { toFunctor := G, linear := (P).mixedLinear F i I (T.tensor.property.2 (𝟙_ C)) }
    exact (RestrictAction.restrict K f).linear
  exact ⟨_,⟨ModuleFunctor.transportLinear D (ofFamilyIso (V := V) G e.some)⟩⟩

end CatLib.RelativeSequence.ExteriorRight
