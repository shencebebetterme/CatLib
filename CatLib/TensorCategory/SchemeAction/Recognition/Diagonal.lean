/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:01:43 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Coherence
public import CatLib.TensorCategory.SchemeAction.Recognition.Comparison

/-! # The comparison on the cofree parameter represents the entire diagonal -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction Bimonad
attribute [local instance] algebra
variable {D : Type*} [Category.{u} D] [TensorCategory k D] [FiniteAbelianCategory k D]
  {T : Monad D} [IsBimonad T] (s : Family k H T)
local notation "M" => leftActionMonad D (cofree k H)

@[reassoc] theorem evaluate_tensor (X Y : D) (p : Module.Dual k V.V) :
    letI := s.onModules
    (tests s).evaluate X Y p ≫ ((s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom) = s.pair V X Y p := by
  let := s.onModules
  change (s.shiftParam (bind p) (X ⊗ Y) ≫ delta s X Y) ≫ _ = _
  rw [assoc,delta_eval,s.cofree_eval,← assoc,bind_eval]
  rfl

theorem simultaneous (V : FiniteModuleRep k H) (X Y Z : D)
    (f : Module.Dual k V.V →ₗ[k] (Z ⟶ s.shift (A) X ⊗ s.shift (A) Y))
    (l : ∀ h p, f (p.comp (V.ρ h)) = f p ≫ s.shiftParam (point (k := k) h) X ▷ s.shift (A) Y)
    (r : ∀ h p, f (p.comp (V.ρ h)) = f p ≫ s.shift (A) X ◁ s.shiftParam (point (k := k) h) Y) :
    letI := s.onModules
    ∃! g : Z ⟶ s.shift V (X ⊗ Y), ∀ p, g ≫ (tests s).evaluate X Y p = f p := by
  let := s.onModules
  let := s.comm
  let i := (s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom
  let b := (Linear.rightComp k Z i).comp f
  have u (h : H) (p : Module.Dual k V.V) :
      b (p.comp (V.ρ h)) = b p ≫ s.op X h ▷ T.obj Y := by
    simp only [b,i,LinearMap.comp_apply,Linear.rightComp_apply]
    rw [l,assoc,assoc,← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom,id_comp,comp_id,point_op]
  have v (h : H) (p : Module.Dual k V.V) :
      b (p.comp (V.ρ h)) = b p ≫ T.obj X ◁ s.op Y h := by
    simp only [b,i,LinearMap.comp_apply,Linear.rightComp_apply]
    rw [r,assoc,assoc,← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom,id_comp,comp_id,point_op]
  obtain ⟨g,e,t⟩ := s.diagonal_lift (V := covectors V) (X := X) (Y := Y) b u v
  refine ⟨g,fun p => ?_,fun m h => t m fun p => ?_⟩
  · rw [← cancel_mono ((s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom),assoc,evaluate_tensor]
    exact e p
  · exact (congrArg (m ≫ ·) (evaluate_tensor s X Y (V := V) p).symm).trans
      ((assoc _ _ i).symm.trans (congrArg (· ≫ i) (h p)))

end Recognition
end CatLib.SchemeAction