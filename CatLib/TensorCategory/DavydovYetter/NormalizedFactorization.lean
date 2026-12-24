/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:05:03 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Normalization
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # An exact criterion for factorization in FGS Lemma 4.11

Inside the unnormalized complex, the cocycles that literally factor
are precisely the normalized ones. The proof chooses a specific
first coefficient and a specific degree-one factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B E : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)

/-- The kernel of the counit is the first intermediate object. -/
abbrev firstKernel : RelativeCenter F := kernel ((G).ε.app A)

def firstKernelCycle : cycles k p A (firstKernel p A) 1 :=
  cyclesEquiv k p A _ 1
    ⟨CatLib.Bar.kernelCycle (G) A, CatLib.Bar.kernelCycle_closed (G) A⟩

/-- A canonical reduction of the degree by one, without quotienting. -/
def peelCycle (f : cycles k p A E (n+1)) : cycles k p (firstKernel p A) E n :=
  let t := (cyclesEquiv k p A E (n+1)).symm f
  letI := comonad_additive p
  cyclesEquiv k p _ E n ⟨CatLib.Bar.peel (G) n (X := A) t.val,
    CatLib.Bar.peel_closed (G) (n := n) (X := A) t.val t.property⟩

theorem normalized_peel (f : cycles k p A E (n+1)) (hf : Normalized k p A E (n+1) f) :
    Normalized k p (firstKernel p A) E n (peelCycle k p A E n f) := by
  unfold peelCycle
  rw [normalized_comparison]
  exact CatLib.Bar.peel_normalized (G) (X := A) (n := n) _ hf

theorem recover_peel (f : cycles k p A E (n+1)) (hf : Normalized k p A E (n+1) f) :
    regradeCycle k p A E (Nat.one_add n)
      (productCycle k p A (firstKernel p A) E 1 n
        (firstKernelCycle k p A) (peelCycle k p A E n f)) = f := by
  let := comonad_additive p
  obtain ⟨t, rfl⟩ := (cyclesEquiv k p A E (n+1)).surjective f
  rw [normalized_comparison] at hf
  simp only [firstKernelCycle, peelCycle, productCycle, LinearEquiv.symm_apply_apply]
  apply regradeCycle_eq
  exact CatLib.Bar.recover_peel (G) (X := A) (n := n) t.val hf

/-- A necessary and sufficient condition for the literal cocycle equality. -/
theorem oneProduct_iff_normalized (hn : 0 < n) (f : cycles k p A E n) :
    OneProduct k p A n E f ↔ Normalized k p A E n f := by
  refine ⟨OneProduct.normalized k p A E n f, fun hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n generalizing A with
  | zero => exact True.intro
  | succ n ih =>
    have ht := normalized_peel k p A E (n+1) f hf
    have h := ih (firstKernel p A) (by omega) _ ht
    rw [← recover_peel k p A E (n+1) f hf]
    exact oneProduct_regrade k p A E _ _ (OneProduct.mul k p A (firstKernel p A) E
      1 (n+1) _ _ True.intro h)

end CatLib.DavydovYetter.Bar
