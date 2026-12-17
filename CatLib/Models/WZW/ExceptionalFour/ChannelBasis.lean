/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:04:28 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Charge
public import CatLib.Models.WZW.SpecialLinearFour.Channels

/-! # Multiplicity-free splitting of the G₂ vector fusion rule -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

open MonoidalLinear MonoidalPreadditive BraidedCategory

abbrev X (a : Label) := (labels a).rep
abbrev V := X vector
abbrev tr (A : S) := ribbonTrace ℂ R A

theorem cyclic {A B : S} (f : A ⟶ B) (g : B ⟶ A) : tr A (f ≫ g) = tr B (g ≫ f) :=
  congrArg (TensorCategory.unitEndEquiv S ℂ).symm (R.trace_cyclic f g)

theorem tr_id (a : Label) : tr (X a) (𝟙 _) = dim a := by
  rw [tr, X, ribbonTrace_id_eq_ribbonSimpleDimension, S_positive]
  rfl

theorem θ (a : Label) : R.θ.hom.app (X a) = a.twist • 𝟙 (X a) := by
  rw [← (quantumModel .G₂ 4).twistScalar_eq a]
  exact (twistScalar_smul_id ℂ _ _).symm

theorem simple_ext {A B : S} {f g : A ⟶ B}
    (h : ∀ a (x : X a ⟶ A), x ≫ f = x ≫ g) : f = g := by
  apply hom_ext_from_simple ℂ
  intro i
  obtain ⟨a,rfl⟩ := labels.surjective i
  exact h a

theorem simple_zero {a b : Label} (h : a ≠ b) (f : X a ⟶ X b) : f = 0 := by
  by_contra ne
  let := (isIso_iff_nonzero f).mpr ne
  apply h
  exact labels.injective (by simpa [X] using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩)

theorem path_zero {a b : Label} (h : ¬Adj a b) (f : X b ⟶ V ⊗ X a) : f = 0 := by
  have := Module.finrank_zero_iff.mp ((vector_fusion a b).trans (ite_eq_right h))
  exact Subsingleton.elim _ _

def channel {a b : Label} (h : Adj a b) : Retract (X b) (V ⊗ X a) := by
  let f := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (X b ⟶ V ⊗ X a) from by rw [vector_fusion, ite_eq_left h]; decide)
  let := mono_of_nonzero_from_simple f.choose_spec
  let := FusionCategory.projective ℂ (X b)
  let := injective_of_projective (X b)
  exact ⟨f.choose, Injective.factorThru (𝟙 _) f.choose, Injective.comp_factorThru ..⟩

theorem inc_ne {a : Label} {A : S} (p : Retract (X a) A) : p.i ≠ 0 := by
  intro e
  exact id_nonzero (X a) (by rw [← p.retract, e, zero_comp])

theorem span {a b : Label} (h : Adj a b) {f : X b ⟶ V ⊗ X a} (n : f ≠ 0)
    (g : X b ⟶ V ⊗ X a) : ∃ c : ℂ, c • f = g :=
  (finrank_eq_one_iff_of_nonzero' _ n).mp ((vector_fusion a b).trans (ite_eq_left h)) g

def proj {a : Label} {A : S} (p : Retract (X a) A) := p.r ≫ p.i

@[reassoc] theorem through {a b d : Label} (p : Retract (X b) (V ⊗ X a)) (h : Adj a b)
    (f : X d ⟶ V ⊗ X a) : f ≫ proj p = if d = b then f else 0 := by
  by_cases e : d = b
  · subst d
    obtain ⟨c,rfl⟩ := span h (inc_ne p) f
    simp [proj, p.retract_assoc]
  · rw [ite_eq_right e, proj, ← Category.assoc, simple_zero e (f ≫ p.r), zero_comp]

theorem tr_proj {a : Label} {A : S} (p : Retract (X a) A) : tr A (proj p) = dim a := by
  rw [proj, cyclic, p.retract, tr_id]



def adjoint : Label := ⟨![1,0], by decide⟩
def symmetric : Label := ⟨![0,2], by decide⟩

def vacuum := channel (show Adj vector empty by decide)
def middle := channel (show Adj vector vector by decide)
def symPart := channel (show Adj vector symmetric by decide)
def adjPart := channel (show Adj vector adjoint by decide)

theorem vector_list : ∀ a, Adj vector a ↔
    a = empty ∨ a = vector ∨ a = symmetric ∨ a = adjoint := by
  decide +kernel

theorem decomp : proj vacuum + proj middle + proj symPart + proj adjPart = 𝟙 (V ⊗ V) := by
  apply simple_ext
  intro a f
  by_cases e : Adj vector a
  · simp only [Preadditive.comp_add,through vacuum (by decide),through middle (by decide),
      through symPart (by decide),through adjPart (by decide),Category.comp_id]
    rcases (vector_list a).mp e with rfl|rfl|rfl|rfl <;> simp (config := { decide := true })
  · rw [path_zero e f,zero_comp,zero_comp]

theorem twist_naturality {a : Label} {A : S} (f : X a ⟶ A) :
    f ≫ R.θ.hom.app A = a.twist • f := by
  have t := R.θ.hom.naturality f
  change f ≫ R.θ.hom.app A = R.θ.hom.app (X a) ≫ f at t
  simp [t, θ, Linear.smul_comp]

end CatLib.WZW.ExceptionalFour
