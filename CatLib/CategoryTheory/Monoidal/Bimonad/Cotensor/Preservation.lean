/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:40:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Interchange

/-! # Preservation of coreflexive equalizers by the cotensor product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

def changeFork {D : Type*} [Category* D] {A B E : D} {e i : E ⟶ A} {f g u v : A ⟶ B}
    {w : e ≫ f = e ≫ g} {h : i ≫ u = i ≫ v} (L : IsLimit (Fork.ofι _ w))
    (a : i = e) (b : u = f) (c : v = g) : IsLimit (Fork.ofι _ h) := by
  subst i u v
  exact L

namespace Cotensor
variable (S : Cotensor H)
variable [HasCoreflexiveEqualizers C]
    (l : ∀ X, PreservesCoreflexive (tensorLeft (C := C) X))
    (r : ∀ X, PreservesCoreflexive (tensorRight (C := C) X))

include l

theorem preservesLeft (X : Comodule H) :
    letI := S.monoidal
    PreservesCoreflexive (tensorLeft X) := by
  let := S.monoidal
  intro M N f g _
  let V := (tensorComonad H).forget
  have p : PreservesCoreflexive ((tensorComonad H) : C ⥤ C) := l H
  have := p.coalgebras
  have := p.forget f g
  let e := equalizer.ι f g
  have w : e ≫ f = e ≫ g := equalizer.condition f g
  have h : IsCoreflexivePair f.f g.f := map_coreflexive V f g
  have y : e.f ≫ f.f = e.f ≫ g.f := congrArg Comonad.Coalgebra.Hom.f w
  let L : IsLimit (Fork.ofι _ y) :=
    isLimitForkMapOfIsLimit V w (equalizerIsEqualizer f g)
  have := l X.A f.f g.f
  let R := isLimitForkMapOfIsLimit (tensorLeft X.A) y L
  have := l (X.A ⊗ H) f.f g.f
  have : Mono ((X.A ⊗ H) ◁ e.f) := mono_of_isLimit_fork
    (isLimitForkMapOfIsLimit (tensorLeft (X.A ⊗ H)) y L)
  have : Mono (X.A ◁ H ◁ e.f) := mono_left_twice X.A H e.f
  refine preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer f g) ?_
  have := map_coreflexive (tensorLeft X) f g
  let := (p.creates ((tensorLeft X).map f) ((tensorLeft X).map g)).some
  refine (isLimitMapConeForkEquiv (tensorLeft X) w).symm ?_
  apply isLimitOfIsLimitForkMap V
  have : Mono ((Comonad.Coalgebra.Hom.f (𝟙 X)) ⊗ₘ H ◁ e.f) := by
    rw [Comonad.Coalgebra.id_f,id_tensorHom]
    assumption
  apply S.interchange (𝟙 X) e (𝟙 X) (𝟙 X) f g
    (by simp only [Comonad.Coalgebra.id_f,id_tensorHom,← whiskerLeft_comp,y])
  exact changeFork R (id_tensorHom X.A e.f) (id_tensorHom X.A f.f) (id_tensorHom X.A g.f)

include r

theorem preservesRight (X : Comodule H) :
    letI := S.monoidal
    PreservesCoreflexive (tensorRight X) := by
  let := S.monoidal
  intro M N f g _
  let V := (tensorComonad H).forget
  have p : PreservesCoreflexive ((tensorComonad H) : C ⥤ C) := l H
  have := p.coalgebras
  have := p.forget f g
  let e := equalizer.ι f g
  have w : e ≫ f = e ≫ g := equalizer.condition f g
  have h : IsCoreflexivePair f.f g.f := map_coreflexive V f g
  have y : e.f ≫ f.f = e.f ≫ g.f := congrArg Comonad.Coalgebra.Hom.f w
  let L : IsLimit (Fork.ofι _ y) :=
    isLimitForkMapOfIsLimit V w (equalizerIsEqualizer f g)
  have := r X.A f.f g.f
  let R := isLimitForkMapOfIsLimit (tensorRight X.A) y L
  have := r (H ⊗ X.A) f.f g.f
  have : Mono (e.f ▷ (H ⊗ X.A)) := mono_of_isLimit_fork
    (isLimitForkMapOfIsLimit (tensorRight (H ⊗ X.A)) y L)
  refine preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer f g) ?_
  have := map_coreflexive (tensorRight X) f g
  let := (p.creates ((tensorRight X).map f) ((tensorRight X).map g)).some
  refine (isLimitMapConeForkEquiv (tensorRight X) w).symm ?_
  apply isLimitOfIsLimitForkMap V
  have : Mono (e.f ⊗ₘ H ◁ (Comonad.Coalgebra.Hom.f (𝟙 X))) := by
    rw [Comonad.Coalgebra.id_f,whiskerLeft_id,tensorHom_id]
    assumption
  apply S.interchange e (𝟙 X) f g (𝟙 X) (𝟙 X)
    (by simp only [Comonad.Coalgebra.id_f,tensorHom_id,← comp_whiskerRight,y])
  exact changeFork R (tensorHom_id e.f X.A) (tensorHom_id f.f X.A) (tensorHom_id g.f X.A)

/-- Lemma 6.3, also valid with a lax crossing. -/
theorem coreflexive (b : LaxCentralCoalgebra H) (h : Δ[H] ≫ b.s H = Δ[H]) :
    let S := ofCoreflexive b h l r
    letI := S.monoidal
    b.Cotensorable ∧ HasCoreflexiveEqualizers (Comodule H) ∧
    PreservesCoreflexive (tensorComonad H).forget ∧
    (∀ X : Comodule H, PreservesCoreflexive (tensorLeft X)) ∧
    (∀ X : Comodule H, PreservesCoreflexive (tensorRight X)) := by
  let P := ofCoreflexive b h l r
  have p : PreservesCoreflexive ((tensorComonad H) : C ⥤ C) := l H
  exact ⟨P.cotensorable,p.coalgebras,p.forget,P.preservesLeft l,P.preservesRight l r⟩

end Cotensor
end CatLib.Bimonad
