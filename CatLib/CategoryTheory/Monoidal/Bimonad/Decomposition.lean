/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:54:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Coinvariants

/-! # Decomposition of a right Hopf module -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]
open Limits
namespace RightModule
variable (M : RightModule T)

theorem exists_descent (t : RightPreHopf T) :
    ∃ d : M.obj ⟶ T.free.obj M.obj.A, d ≫ projection M.obj = M.ρ ∧
      d ≫ action M.obj = 𝟙 _ ∧ d.f ≫ T.map M.ρ.f = d.f ≫ T.map (trivial T M.obj.A) := by
  let _ : ∀ N : T.Algebra, IsIso (projection N) := t
  let d := M.ρ ≫ inv (projection M.obj)
  have e : d ≫ projection M.obj = M.ρ := by simp [d]
  refine ⟨d,e,?_,?_⟩
  · rw [← projection_counit,← Category.assoc,e,M.counit]
  · suffices d ≫ T.free.map M.ρ.f = d ≫ T.free.map (trivial T M.obj.A) from
      congrArg T.forget.map this
    apply (cancel_mono (projection (M.obj ⊗ T.free.obj (𝟙_ C)) ≫ (α_ _ _ _).hom)).mp
    rw [Category.assoc d,Category.assoc d,projection_natural_assoc,← projection_delta,
      ← Category.assoc d,e,← Category.assoc d,e,M.coassoc]

variable {M}
theorem decomposition (h : RightPreHopf T) (c : M.Coinvariants) (p : c.Preserved) :
    IsIso (induce c.i c.eq) := by
  obtain ⟨d,hd,he,hf⟩ := M.exists_descent h
  obtain ⟨l⟩ := p
  obtain ⟨g,hg⟩ := Fork.IsLimit.lift' l d.f hf
  change g ≫ T.map c.i = d.f at hg
  have id : d.f ≫ M.obj.a = 𝟙 _ := congrArg T.forget.map he
  have lin : T.map d.f ≫ T.μ.app M.obj.A = M.obj.a ≫ d.f := d.h
  have hi : c.i ≫ d.f = c.i ≫ T.η.app M.obj.A := by
    let _ := h M.obj
    apply (cancel_mono (T.forget.map (projection M.obj))).mp
    change (_ ≫ _) ≫ (projection M.obj).f = (_ ≫ _) ≫ (projection M.obj).f
    rw [Category.assoc,Category.assoc,← Monad.Algebra.comp_f,hd,unit_projection,c.eq]
    rfl
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (forget T) ?_ inferInstance
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ T.forget ?_ inferInstance
  change IsIso (T.map c.i ≫ M.obj.a)
  refine ⟨⟨g,?_,?_⟩⟩
  · let _ : Mono (T.map c.i) := mono_of_isLimit_fork l
    apply (cancel_mono (T.map c.i)).mp
    rw [Category.assoc,Category.assoc,hg,← lin,← T.map_comp_assoc,hi,T.map_comp,
      Category.assoc,T.right_unit]
    simp
  · rw [← Category.assoc,hg,id]

/-- Theorem 4.5. The map out of the free module is r ∘ T(i). -/
noncomputable def decompositionIso [LeftRigidCategory C] (s : RightAntipode T)
    (c : M.Coinvariants) (p : c.Preserved) : (free T).obj c.X ≅ M := by
  let _ := decomposition s.rightHopf c p
  exact asIso (induce c.i c.eq)

end RightModule
end CatLib.Bimonad
