/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:40:13 +08:00
-/
module

public import CatLib.Modular.WZW.Twist
public import CatLib.Models.SlTwo.SU2
public import CatLib.Models.SlTwo.LowLevels
public import CatLib.Models.Fibonacci.Modular

/-! # Explicit modular categories in WZW coordinates

The rank-one Lie algebra uses the quantum Racah construction for all
levels. For any type at level zero and for `E₈` at level one, only the
vacuum remains. For `G₂` at level one, use the Fibonacci ribbon with
positive conformal weight `2/5`. These are explicit models with identified
simple labels and ribbon data. Equivalences with the general quantum-group model
or the affine representation category are separate constructions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory CategoryTheory.Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace A1
variable (k : ℕ)

/-- Dominant `A₁` weights of level at most `k`. -/
abbrev Label := Weight (.A 1) k

/-- The Racah model on `k+1` graded components. -/
abbrev Category := SlTwo.SU2 k

/-- The modular tensor structure for every natural level. -/
abbrev modular : ModularTensorCategory ℂ (Category k) := SlTwo.SU2.modular k

/-- The line in the degree given by the only Dynkin coordinate. -/
abbrev line (a : Label k) : Category k := SlTwo.SU2.line k (Weight.equivA1 k a)

/-- The Dynkin weights account for all simple objects. -/
def labels : Label k ≃ SimpleClass (Category k) :=
  (Weight.equivA1 k).trans (SlTwo.SU2.labels k)

theorem rank : Nat.card (SimpleClass (Category k)) = k + 1 := SlTwo.SU2.rank k

/-- The summands of a product of lines are the allowed Dynkin labels. -/
def tensorLines (a b : Label k) :
    line k a ⊗ line k b ≅ ⨁ fun i : {c : Label k //
      SlTwo.fusion k (Weight.equivA1 k a) (Weight.equivA1 k b) (Weight.equivA1 k c) = 1} =>
        line k i.val := by
  let P := fun i => SlTwo.fusion k (Weight.equivA1 k a) (Weight.equivA1 k b) i = 1
  let e : Subtype (P ∘ Weight.equivA1 k) ≃ Subtype P :=
    Equiv.subtypeEquiv (Weight.equivA1 k) (fun _ => Iff.rfl)
  exact SlTwo.SU2.tensorLines k _ _ ≪≫ (biproduct.whiskerEquiv e (fun _ => Iso.refl _)).symm

/-- Truncated Clebsch–Gordan coefficients computed on actual Hom spaces. -/
theorem multiplicity (a b c : Label k) :
    Module.finrank ℂ (line k c ⟶ line k a ⊗ line k b) =
      SlTwo.fusion k (Weight.equivA1 k a) (Weight.equivA1 k b) (Weight.equivA1 k c) :=
  SlTwo.SU2.multiplicity k _ _ _

/-- The positive ribbon dimension is the quantum integer `[a₀ + 1]`. -/
theorem trace_line (a : Label k) :
    ((RibbonCategory.ribbon (C := Category k)).trace (𝟙 (line k a))).asHom =
      (SlTwo.qdim k (Weight.equivA1 k a) : ℂ) • 𝟙 (𝟙_ (Category k)) :=
  SlTwo.SU2.trace_line k _

/-- The conformal twist is `exp(πi a₀(a₀ + 2) / (2(k + 2)))`. -/
theorem twist_line (a : Label k) :
    (RibbonCategory.ribbon (C := Category k)).θ.hom.app (line k a) =
      Complex.exp (Real.pi * Complex.I * ((a.val 0 : ℂ) * ((a.val 0 : ℂ) + 2)) /
        (2 * ((k : ℂ) + 2))) • 𝟙 (line k a) :=
  SlTwo.SU2.twist_line k _

/-- Rank-one conformal twists in highest-weight coordinates. -/
theorem twist_eq (a : Label k) : a.twist = SlTwo.twist k (Weight.equivA1 k a) := by
  rw [Weight.twist, Weight.casimir_A1, DynkinType.dualCoxeter_A,SlTwo.twist_def]
  apply congrArg Complex.exp
  change _ = Real.pi * Complex.I * ((a.val 0 : ℂ) * ((a.val 0 : ℂ) + 2)) /
    (2 * ((k : ℂ) + 2))
  rw [div_mul_eq_div_div]
  push_cast
  ring

/-- The Racah ribbon realizes the twist computed from the basic form. -/
theorem twist_casimir (a : Label k) :
    (RibbonCategory.ribbon (C := Category k)).θ.hom.app (line k a) =
      a.twist • 𝟙 (line k a) := by
  rw [twist_eq]
  exact SlTwo.SU2.twist_line k _

/-- In Dynkin coordinates the categorical matrix is the vacuum-normalized sine matrix. -/
theorem sMatrix_eq (a b : Label k) :
    (RibbonCategory.ribbon (C := Category k)).sMatrix ℂ (labels k a) (labels k b) =
      SlTwo.complexS k (Weight.equivA1 k a) (Weight.equivA1 k b) :=
  congrFun (congrFun (SlTwo.SU2.sMatrix_eq k) (Weight.equivA1 k a)) (Weight.equivA1 k b)

/-- The normalized matrix in the unitary Kac–Peterson convention. -/
theorem normalizedS_eq (a b : Label k) :
    (SlTwo.sineMatrix k 0 0 : ℂ) *
        (RibbonCategory.ribbon (C := Category k)).sMatrix ℂ (labels k a) (labels k b) =
      (SlTwo.sineMatrix k (Weight.equivA1 k a) (Weight.equivA1 k b) : ℂ) :=
  SlTwo.SU2.normalizedS_eq k _ _

end A1

namespace LevelZero
variable (t : DynkinType)

/-- At level zero only the vacuum survives for every simple type. -/
abbrev Label := Weight t 0

/-- Use the one-component Racah category for the vacuum theory. -/
abbrev Category (_ : DynkinType) := SlTwo.SU2 0

abbrev modular : ModularTensorCategory ℂ (Category t) := SlTwo.SU2.modular 0

/-- All level-zero weights give the vacuum line. -/
abbrev line (_ : Label t) : Category t := SlTwo.SU2.line 0 0

def labels : Label t ≃ SimpleClass (Category t) :=
  (Equiv.ofUnique _ (Fin 1)).trans (SlTwo.SU2.labels 0)

theorem rank : Nat.card (SimpleClass (Category t)) = 1 := SlTwo.SU2.rank 0

def tensorLines (a b : Label t) : line t a ⊗ line t b ≅ line t (Weight.vacuum _ _) :=
  λ_ (line t b)

theorem twist_line (a : Label t) :
    (RibbonCategory.ribbon (C := Category t)).θ.hom.app (line t a) = 𝟙 (line t a) := by
  simpa only [SlTwo.twist_zero, one_smul] using SlTwo.SU2.twist_line 0 0

theorem twist_casimir (a : Label t) :
    (RibbonCategory.ribbon (C := Category t)).θ.hom.app (line t a) = a.twist • 𝟙 (line t a) := by
  rw [Subsingleton.elim a (Weight.vacuum _ _), twist_line, Weight.twist_vacuum, one_smul]

theorem trace_line (a : Label t) :
    ((RibbonCategory.ribbon (C := Category t)).trace (𝟙 (line t a))).asHom =
      𝟙 (𝟙_ (Category t)) := by
  simpa only [SlTwo.qdim_zero, Complex.ofReal_one, one_smul] using SlTwo.SU2.trace_line 0 0

theorem sMatrix_eq (a b : Label t) :
    (RibbonCategory.ribbon (C := Category t)).sMatrix ℂ (labels t a) (labels t b) = 1 := by
  refine (congrFun (congrFun (SlTwo.SU2.sMatrix_eq 0) 0) 0).trans ?_
  exact congrArg Complex.ofReal (SlTwo.qdim_zero 0) |>.trans Complex.ofReal_one

end LevelZero

namespace E8LevelOne

abbrev Label := Weight .E₈ 1

/-- Every comark of `E₈` is at least two, hence no nonzero level-one label exists. -/
theorem eq_vacuum (a : Label) : a = Weight.vacuum _ _ := by
  apply Subtype.ext
  funext i
  have hi : 2 ≤ DynkinType.E₈.comark i := (by decide : ∀ j, 2 ≤ DynkinType.E₈.comark j) i
  have h : DynkinType.E₈.comark i * a.val i ≤ 1 :=
    (Finset.single_le_sum (f := fun j => DynkinType.E₈.comark j * a.val j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans a.property
  change a.val i = 0
  by_contra ne
  exact (by omega : ¬2 ≤ 1) ((hi.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ne))).trans h)

/-- The level-one `E₈` theory has the same underlying ribbon category as level zero. -/
abbrev Category := LevelZero.Category .E₈

abbrev modular : ModularTensorCategory ℂ Category := LevelZero.modular .E₈

def weight : Label ≃ LevelZero.Label .E₈ where
  toFun _ := Weight.vacuum _ _
  invFun _ := Weight.vacuum _ _
  left_inv a := (eq_vacuum a).symm
  right_inv _ := Subsingleton.elim _ _

abbrev line (a : Label) : Category := LevelZero.line .E₈ (weight a)

def labels : Label ≃ SimpleClass Category := weight.trans (LevelZero.labels .E₈)

theorem rank : Nat.card (SimpleClass Category) = 1 := LevelZero.rank _

def tensorLines (a b : Label) : line a ⊗ line b ≅ line (Weight.vacuum _ _) :=
  LevelZero.tensorLines .E₈ (weight a) (weight b)

theorem twist_line (a : Label) :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line a) = 𝟙 (line a) :=
  LevelZero.twist_line .E₈ (weight a)

theorem twist_casimir (a : Label) :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line a) = a.twist • 𝟙 (line a) := by
  rw [eq_vacuum a, twist_line, Weight.twist_vacuum, one_smul]

theorem trace_line (a : Label) :
    ((RibbonCategory.ribbon (C := Category)).trace (𝟙 (line a))).asHom = 𝟙 (𝟙_ Category) :=
  LevelZero.trace_line .E₈ (weight a)

theorem sMatrix_eq (a b : Label) :
    (RibbonCategory.ribbon (C := Category)).sMatrix ℂ (labels a) (labels b) = 1 :=
  LevelZero.sMatrix_eq .E₈ (weight a) (weight b)

end E8LevelOne

namespace G2LevelOne

abbrev Label := Weight .G₂ 1

/-- In Mathlib's long-root-first order the seven-dimensional representation
has Dynkin coordinates `(0,1)`. -/
def ω₂ : Label := ⟨![0,1], by decide⟩

/-- The constraint `2a₀ + a₁ ≤ 1` leaves the vacuum and the short-node fundamental. -/
theorem cases_weight (a : Label) : a = Weight.vacuum _ _ ∨ a = ω₂ := by
  have h : 2 * a.val 0 + a.val 1 ≤ 1 := by
    have h := a.property
    change (∑ i : Fin 2, DynkinType.G₂.comark i * a.val i) ≤ 1 at h
    simpa [Fin.sum_univ_two, DynkinType.comark] using h
  have z : a.val 0 = 0 := by omega
  rcases (show a.val 1 = 0 ∨ a.val 1 = 1 by omega) with h | h
  · left
    apply Subtype.ext
    exact funext (Fin.forall_fin_two.mpr ⟨z,h⟩)
  · right
    apply Subtype.ext
    exact funext (Fin.forall_fin_two.mpr ⟨z,h⟩)

/-- Send the vacuum to the unit and the short-node weight to `τ`. -/
def weight : Label ≃ Fibonacci.Label where
  toFun a := if a.val 1 = 0 then .vacuum else .tau
  invFun
    | .vacuum => Weight.vacuum _ _
    | .tau => ω₂
  left_inv a := by rcases cases_weight a with rfl | rfl <;> rfl
  right_inv i := by cases i <;> rfl

abbrev Category := Fibonacci.Category

abbrev modular : ModularTensorCategory ℂ Category := Fibonacci.modularFusionCategory

abbrev line (a : Label) : Category := GradedVec.line ℂ (weight a)

def labels : Label ≃ SimpleClass Category := weight.trans (GradedVec.simpleClassEquiv ℂ)

theorem rank : Nat.card (SimpleClass Category) = 2 := by
  rw [← Nat.card_congr labels, Nat.card_congr weight, Nat.card_eq_fintype_card]
  decide

/-- The square of the fundamental object is the sum of the two simples. -/
def fundamentalSquare : line ω₂ ⊗ line ω₂ ≅ line (Weight.vacuum _ _) ⊞ line ω₂ :=
  Fibonacci.tauTensorTau

theorem multiplicity (a b c : Label) :
    Module.finrank ℂ (line c ⟶ line a ⊗ line b) =
      if Fibonacci.allowed (weight a) (weight b) (weight c) then 1 else 0 :=
  lineTensor_multiplicity (k := ℂ) Fibonacci.channels _ _ _

theorem trace_line (a : Label) :
    ((RibbonCategory.ribbon (C := Category)).trace (𝟙 (line a))).asHom =
      Fibonacci.dimension (weight a) • 𝟙 (𝟙_ Category) :=
  Fibonacci.trace_line (weight a)

theorem twist_line (a : Label) :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line a) =
      (Fibonacci.twist (weight a) : ℂ) • 𝟙 (line a) := by
  apply FusionChannels.from_line_ext
  rfl

/-- The `G₂` fundamental has conformal weight `2/5`, selecting the
positive `exp(4πi/5)` Fibonacci twist. -/
theorem twist_fundamental :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line ω₂) =
      Complex.exp (4 * Real.pi * Complex.I / 5) • 𝟙 (line ω₂) := by
  rw [twist_line, ← SlTwo.twist_fibonacci]
  apply congrArg (fun z : ℂ => Complex.exp z • 𝟙 (line ω₂))
  change Real.pi * Complex.I * (((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) + 2)) /
    (2 * (((3 : ℕ) : ℂ) + 2)) = _
  push_cast
  ring

/-- For the short-node fundamental the quadratic Casimir is four. -/
theorem casimir_fundamental : ω₂.casimir = 4 := by
  rw [Weight.casimir_G₂]
  norm_num [ω₂]

/-- The Fibonacci twist agrees with the one from the `G₂` basic form
at shifted level five, for both simple objects. -/
theorem twist_casimir (a : Label) :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line a) = a.twist • 𝟙 (line a) := by
  rcases cases_weight a with rfl | rfl
  · rw [twist_line, Weight.twist_vacuum]
    rfl
  · rw [twist_fundamental, Weight.twist, casimir_fundamental, DynkinType.dualCoxeter_G₂]
    apply congrArg (fun z : ℂ => Complex.exp z • 𝟙 (line ω₂))
    push_cast
    ring

/-- The Hopf-link matrix in vacuum and fundamental order has rows
`(1,φ)` and `(φ,-1)`, where `φ` is the golden ratio. -/
theorem sMatrix_eq (a b : Label) :
    (RibbonCategory.ribbon (C := Category)).sMatrix ℂ (labels a) (labels b) =
      Fibonacci.S (weight a) (weight b) :=
  congrFun (congrFun Fibonacci.sMatrix_eq (weight a)) (weight b)

end G2LevelOne
end CatLib.WZW
end
