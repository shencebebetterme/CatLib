/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:56:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Exactness
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.MonoidalComparison

/-! # Reconstruction from the induced central coalgebra in Theorem 6.14 -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Exactness
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
open Induced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C}

variable (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal] (p : B a)
local notation "H" => F.obj (𝟙_ C)
attribute [local instance] coalgebra

include a p in
theorem middle : MiddleLimit F := by
  have := p.source.eq
  have := (toMonad a p).conservative
  exact middle_limit a p.left p.eq p.source.left (unit_limit a.toMonad (toMonad a p).eq)

include a p in
theorem stable : MiddleStable F := by
  have := u_iso a (p.left (𝟙_ C))
  have := (beck a p).2
  intro X Y
  have t : IsCoreflexivePair (r F X ▷ F.obj Y ≫ (α_ _ _ _).hom) (F.obj X ◁ l F Y) := by
    rw [← K_first a X Y,← K_second a X Y]
    infer_instance
  exact p.target.left H _ _

/-- Theorem 6.14, (B) to (C). -/
theorem toCentral :
    letI := u_iso a (p.left (𝟙_ C))
    Central H (central a) := by
  have := u_iso a (p.left (𝟙_ C))
  have := v_iso a (fun X => p.right X (𝟙_ C))
  have := p.conservative
  have := p.conservative'
  let := a.isLeftAdjoint
  let i : U ⋙ F ≅ tensorLeft H := ComonadIso.toNatIso (comparison a)
  have q : PreservesReflexive F := fun _ _ => by infer_instance
  refine ⟨p.target,cocommutative a,fun X => inferInstanceAs (IsIso (Induced.s a X)),
    reflectsIsomorphisms_of_iso i,?_⟩
  intro M N f g _
  have := PreservesReflexive.comp p.coeq q f g
  exact preservesColimit_of_natIso _ i

/-- Both comparison equivalences in (B), with the cotensor tensor constraint. -/
theorem reconstruction :
    letI := u_iso a (p.left (𝟙_ C))
    letI := (beck a p).2
    (Monad.comparison a).IsEquivalence ∧ (Comonad.comparison a).IsEquivalence ∧
      (central a).Cotensorable ∧ IsCotensorComparison a (middle a p) := by
  have := u_iso a (p.left (𝟙_ C))
  have := (beck a p).2
  exact ⟨(beck a p).1,(beck a p).2,cotensorable a (middle a p) (stable a p),
    comparison_monoidal a (middle a p)⟩

end CatLib.Bimonad.Exactness
