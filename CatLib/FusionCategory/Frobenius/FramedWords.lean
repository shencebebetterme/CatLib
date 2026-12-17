/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:39:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlacementCycle

/-! # Integral ribbon traces for framed braids on arbitrary words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

def Framed (A B : Word C) (e : A.obj ≅ B.obj) : Prop :=
  ∀ T : C, Tracked (frames r T) A B e

variable {r} {A B D E : Word C}

namespace Framed

theorem trans {e : A.obj ≅ B.obj} {f : B.obj ≅ D.obj}
    (h : Framed r A B e) (l : Framed r B D f) : Framed r A D (e ≪≫ f) :=
  fun T => (h T).trans (l T)

theorem symm {e : A.obj ≅ B.obj} (h : Framed r A B e) : Framed r B A e.symm :=
  fun T => (h T).symm

theorem tensor {e : A.obj ≅ B.obj} {f : D.obj ≅ E.obj}
    (h : Framed r A B e) (l : Framed r D E f) :
    Framed r (.pair A D) (.pair B E) (e ⊗ᵢ f) := fun T => (h T).tensor (l T)

variable (r A B D)

theorem refl : Framed r A A (Iso.refl _) := fun _ => Tracked.refl _ _

theorem assoc : Framed r (.pair (.pair A B) D) (.pair A (.pair B D)) (α_ _ _ _) :=
  fun _ => Tracked.assoc _ _ _ _

theorem left : Framed r (.pair .nil A) A (λ_ _) := fun _ => Tracked.left _ _

theorem right : Framed r (.pair A .nil) A (ρ_ _) := fun _ => Tracked.right _ _

theorem braid : Framed r (.pair A B) (.pair B A) (β_ _ _) := fun _ => Tracked.braid _ _ _

theorem framing : Framed r A A (r.θ.app A.obj) := by
  intro T
  induction A with
  | nil =>
    apply (Tracked.refl (frames r T) .nil).of_hom
    exact twist_tensorUnit r.toBraidingTwist
  | atom X =>
    constructor
    · intro m n j hj
      cases hj with
      | atom m _ hi =>
        refine ⟨_,.atom m X (frames_twist r X hi).1,1,?_⟩
        simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,
          Category.comp_id,whiskerLeft_comp]
        rfl
    · intro m n j hj
      cases hj with
      | atom m _ hi =>
        refine ⟨_,.atom m X (frames_twist r X hi).2,1,?_⟩
        simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,
          Category.comp_id,whiskerLeft_comp]
        rfl
  | pair A B ha hb =>
    apply (((braid r A B T).trans (braid r B A T)).trans (ha.tensor hb)).of_hom
    exact r.tensor _ _


variable {r A}

theorem eigenvalue (h : MonochromaticBraidSpectrum ℂ C)
    {e : A.obj ≅ A.obj} (he : Framed r A A e) (S : C) [Simple S] (x : ℂ)
    (hx : Module.End.HasEigenvalue (Linear.rightComp ℂ S e.hom) x) :
    IsIntegral ℤ x := by
  obtain ⟨T,hT⟩ := exists_color r A
  obtain ⟨n,j,hj⟩ := hT T (Retract.refl _) 0
  obtain ⟨k,hk,b,a,ha⟩ := Carries.cycle_power (he T).1 (frames_finite r) (frames_split r) hj
  obtain ⟨u,hu,hne⟩ := hx.exists_hasEigenvector
  have hu' : u ≫ e.hom = x • u := Module.End.mem_eigenspace_iff.mp hu
  have pow (m : ℕ) : u ≫ ((End.of e.hom)^m).asHom = x^m • u := by
    induction m with
    | zero => simp
    | succ m ih =>
      erw [pow_succ',End.mul_asHom,← Category.assoc,ih,Linear.smul_comp,hu',smul_smul,pow_succ]
  apply IsIntegral.of_pow hk
  apply h T S n b
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := u ≫ a.i)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · change (u ≫ a.i) ≫ move T b = _
    rw [Category.assoc,← ha,← Category.assoc,pow,Linear.smul_comp]
  · intro hz
    apply hne
    simpa [a.retract] using congrArg (· ≫ a.r) hz

theorem integral (h : MonochromaticBraidSpectrum ℂ C)
    {e : A.obj ≅ A.obj} (he : Framed r A A e) :
    IsIntegral ℤ (ribbonTrace ℂ r A.obj e.hom) := by
  have hi := ribbonTrace_pow_isIntegral_of_integral_eigenvalues ℂ r (End.of e.hom)
    (fun i => eigenvalue h he i.rep) 1
  rw [pow_one] at hi
  exact hi

end Framed

end CatLib.Frobenius.Alexander
