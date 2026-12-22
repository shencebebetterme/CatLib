/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:12:02 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.EvenPart

/-! # Projective presentations of all summands of tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat

open MonoidalCategory FiniteDepth
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]

variable {P : Inclusion N M}
namespace Basis
variable (B : Basis P)

def frameAction {X : ModuleCat.{0} N} (D : Frame X) : Frame (P.action.obj X) := by
  let e := B.coefficientIso
  let p (i : Fin D.size) := P.action.map (D.p i) ≫ e.inv
  let q (i : Fin D.size) := e.hom ≫ P.action.map (D.q i)
  have : P.action.Additive := { map_add := rfl }
  exact Frame.combine (fun _ => B.frame) p q (by
    simp only [p,q,Category.assoc,Iso.inv_hom_id_assoc,← Functor.map_comp]
    rw [← Functor.map_sum,D.total,P.action.map_id])

def ofRetract {X Y : ModuleCat.{0} N} (E : Frame Y) (r : Retract X Y) : Frame X where
  size := E.size
  p i := r.i ≫ E.p i
  q i := E.q i ≫ r.r
  total := by
    simp only [Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (E.p _) (E.q _) r.r,← Preadditive.sum_comp,E.total,
      Category.id_comp,r.retract]

def powerFrame : ∀ n, Frame (tensorPowerObject B.canonical n).V
  | 0 => Frame.unit N
  | n+1 => ofRetract (B.frameAction (powerFrame n)) (Retract.ofIso
      (B.actionIso (tensorPowerObject B.canonical n)))

theorem summand_frame (Y : CentralBimodule ℂ N) (h : summand B.canonical Y) :
    Nonempty (Frame Y.V) := by
  obtain ⟨n,⟨r⟩⟩ := h
  exact ⟨ofRetract (B.powerFrame n) (r.map (CentralBimodule.forget ℂ N))⟩

end Basis

end CatLib.Subfactor
