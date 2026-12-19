/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:20:00 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.FromKernel
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # A unit obstruction to fullness in the endofunctor target -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ActionObstruction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N]
    (ss : ∀ X : M, IsFiniteSemisimple X) (J : M ⥤ N) [J.Additive] [J.Faithful]

include ss in
/-- A faithful additive functor out of a semisimple category of
rank at least two has two distinct noninvertible endomorphisms. -/
theorem two_nonunits (a b : SimpleClass M) (h : a ≠ b) :
    ∃ f g : J ⟶ J, ¬ IsIso f ∧ ¬ IsIso g ∧ f ≠ g := by
  let u (i : SimpleClass M) : J.obj i.rep ⟶ J.obj i.rep := if i = a then 𝟙 _ else 0
  have nat (i j : SimpleClass M) (f : i.rep ⟶ j.rep) : J.map f ≫ u j = u i ≫ J.map f := by
    by_cases z : f = 0
    · simp [z]
    let := isIso_of_hom_simple z
    have eq : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
    subst j
    unfold u
    split <;> simp
  let p := Semisimple.extend J J ss u nat
  have hi (i : SimpleClass M) : 𝟙 (J.obj i.rep) ≠ 0 := by
    intro e
    apply id_nonzero i.rep
    apply J.map_injective
    simpa using e
  have ne (f : J ⟶ J) (w : f.app b.rep = 0) : ¬ IsIso f := by
    intro hf
    exact hi b ((IsZero.of_mono_eq_zero _ w).eq_of_src _ _)
  refine ⟨p,0,ne p ?_,ne _ rfl,?_⟩
  · rw [show p.app b.rep = u b from Semisimple.extend_rep J J ss u nat b]
    simp [u,h.symm]
  · intro e
    have r := Semisimple.extend_rep J J ss u nat a
    change p.app a.rep = u a at r
    apply hi a
    simpa [e,u] using r.symm

section
variable {k : Type v} [Field k] {B C L : Type*} {W : Type (v+1)}
    [Category.{v} B] [Category.{v} C] [Category.{v} L] [Category.{v} W]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    (T : DeligneTensorProduct.{v,v+1} k C L W)

/-- The unit of C ⊠ End(L) restricts to the fully faithful slice.
Consequently a strong monoidal functor from a tensor category to this
target cannot be full when L is semisimple of rank at least two. -/
theorem not_full (semi : ∀ X : L, IsFiniteSemisimple X) (a b : SimpleClass L) (h : a ≠ b) :
    letI := rightAction T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ W k) [F.Monoidal], ¬ F.Full := by
  let := rightAction T
  intro F _ full
  let := RingCategory.simpleUnit (C := B) k
  let G := F ⋙ restriction T
  let P := G.obj (𝟙_ B)
  let J := P.obj
  let v : slice T ≅ J := (rightExactLinear k L W).ι.mapIso
    ((restriction T).mapIso (Functor.Monoidal.εIso F))
  let := slice_faithful T
  let := Functor.Faithful.of_iso v
  let : J.Additive := rightExactFunctor_le_additiveFunctor _ _ _ P.property.1
  obtain ⟨f,g,nf,ng,ne⟩ := two_nonunits semi J a b h
  have zero (p : J ⟶ J) (np : ¬ IsIso p) :
      (ObjectProperty.homMk p : P ⟶ P) = G.map 0 := by
    obtain ⟨r,hr⟩ := G.map_surjective (X := 𝟙_ B) (Y := 𝟙_ B) (ObjectProperty.homMk p)
    by_cases w : r = 0
    · exact hr.symm.trans (congrArg G.map w)
    let := isIso_of_hom_simple w
    apply False.elim
    apply np
    let K := (rightExactLinear k L W).ι
    have e : p = K.map (G.map r) := congrArg K.map hr.symm
    rw [e]
    infer_instance
  exact ne (congrArg (fun p : P ⟶ P => p.hom) ((zero f nf).trans (zero g ng).symm))

end

end CatLib.RelativeSequence.ActionObstruction
