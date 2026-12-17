/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:38:16 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.SpinData
public import CatLib.Models.WZW.SymplecticFour.Adjoint
public import CatLib.FusionCategory.Frobenius.PartialClosure
public import CatLib.FusionCategory.Frobenius.TurnedCap

/-! # The multiplicity-one channels of the vector representation
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour.Spin

open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

open MonoidalLinear Frobenius.Alexander BraidedCategory
open scoped MonoidalCategory

theorem close_crossing {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (X : C) (a : ℂ) (h : r.θ.hom.app X = a • 𝟙 X) :
    close r (β_ X X).hom = a • 𝟙 X := by
  let D := (Xᘁ : C)
  have t := braiding_naturality_right X (η_ X D)
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at t
  unfold close
  rw [cap_turn, Frobenius.Orientation.transpose, h]
  simp only [smul_whiskerRight, whiskerLeft_smul,
    whiskerLeft_comp, Linear.smul_comp, Linear.comp_smul]
  congr 1
  calc
    _ = (ρ_ X).inv ≫ (X ◁ η_ X D ≫ (α_ X X D).inv ≫ (β_ X X).hom ▷ D ≫
        (α_ X X D).hom ≫ X ◁ (β_ X D).hom ≫ (α_ X D X).inv) ≫
          (α_ X D X).hom ≫ X ◁ ε_ X D ≫ (ρ_ X).hom := by simp [D]
    _ = 𝟙 X ⊗≫ (η_ X D ▷ X ⊗≫ X ◁ ε_ X D) ⊗≫ 𝟙 X := by rw [t]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

abbrev R := RibbonCategory.ribbon (C := S)
abbrev X (a : Label) := (labels a).rep
abbrev V := X vector
abbrev Y := X rho
abbrev tr (A : S) := ribbonTrace ℂ R A

theorem cyclic {A B : S} (f : A ⟶ B) (g : B ⟶ A) : tr A (f ≫ g) = tr B (g ≫ f) :=
  congrArg (TensorCategory.unitEndEquiv S ℂ).symm (R.trace_cyclic f g)

theorem tr_id (a : Label) : tr (X a) (𝟙 _) = dim a := by
  rw [tr, X, ribbonTrace_id_eq_ribbonSimpleDimension, S_positive]
  rfl

theorem θ (a : Label) : R.θ.hom.app (X a) = a.twist • 𝟙 (X a) := by
  rw [← labelled_twist_scalar]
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

def vacuum := channel (show Adj vector empty by decide)
def exterior := channel (show Adj vector wedge by decide)
def symmetric := channel (show Adj vector sym by decide)

theorem decomp : proj vacuum + proj exterior + proj symmetric = 𝟙 (V ⊗ V) := by
  apply simple_ext
  intro a f
  by_cases e : Adj vector a
  · simp only [Preadditive.comp_add, through vacuum (by decide), through exterior (by decide),
      through symmetric (by decide), Category.comp_id]
    rcases (adj_vector a).mp e with rfl|rfl|rfl <;>
      simp [show empty ≠ wedge by decide, show empty ≠ sym by decide,
        show wedge ≠ sym by decide, show wedge ≠ empty by decide, show sym ≠ empty by decide,
        show sym ≠ wedge by decide]
  · rw [path_zero e f, zero_comp, zero_comp]

theorem adj_nb (i : I) : Adj rho (nb i) := (adj_rho _).mpr ⟨i,rfl⟩
def part (i : I) := channel (adj_nb i)
def P (i : I) := proj (part i)

theorem P_sum : ∑ i, P i = 𝟙 (V ⊗ Y) := by
  apply simple_ext
  intro a f
  by_cases e : Adj rho a
  · obtain ⟨j,rfl⟩ := (adj_rho _).mp e
    simp [Preadditive.comp_sum, P, through _ (adj_nb _), nb_inj.eq_iff]
  · rw [path_zero e f, zero_comp, zero_comp]

@[reassoc] theorem P_mul (i j : I) : P i ≫ P j = if i = j then P i else 0 := by
  change ((part i).r ≫ (part i).i) ≫ P j = _
  rw [Category.assoc]
  simp only [P, through _ (adj_nb _), nb_inj.eq_iff]
  split <;> simp [proj]

end CatLib.WZW.SymplecticFour.Spin
