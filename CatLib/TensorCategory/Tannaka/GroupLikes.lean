/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:05:58 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Characters
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-! # Group-like elements in a finite cocommutative coalgebra

The points and tangent vectors of the convolution algebra `Q*ᵛ` are
the group-like and relatively primitive elements of `Q`. This gives a
splitting criterion that does not require any multiplication on `Q`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open Module Coalgebra TensorProduct WithConv FiniteDual
open scoped TensorProduct

variable {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q] [Coalgebra k Q]

local notation "A" => WithConv (Dual k Q)

theorem pair_mul (a b : A) (v : Q) :
    (a * b).ofConv v = pair a.ofConv b.ofConv (comul v) := by
  rw [LinearMap.convMul_apply]
  induction comul (R := k) v with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A group-like element is a character of the convolution algebra. -/
def groupLikeCharacter (g : Q) (hg : IsGroupLikeElem k g) : A →ₐ[k] k := by
  refine AlgHom.ofLinearMap ((Dual.eval k Q g).comp
    (WithConv.linearEquiv k (Dual k Q)).toLinearMap) ?_ ?_
  · change (1 : A).ofConv g = 1
    simp [hg.counit_eq_one]
  · intro a b
    change (a*b).ofConv g = a.ofConv g * b.ofConv g
    rw [pair_mul, hg.comul_eq_tmul_self, pair_tmul]

variable [FiniteDimensional k Q]

omit [Coalgebra k Q] in
private theorem represented (d : Dual k A) : ∃ t : Q, ∀ a : A, d a = a.ofConv t := by
  obtain ⟨t, ht⟩ := (evalEquiv k Q).surjective
    (d.comp (WithConv.linearEquiv k (Dual k Q)).symm.toLinearMap)
  exact ⟨t, fun a => (DFunLike.congr_fun ht a.ofConv).symm⟩

omit [Coalgebra k Q] in
private theorem tensor_ext {x y : Q ⊗[k] Q}
    (h : ∀ a b : A, pair a.ofConv b.ofConv x = pair a.ofConv b.ofConv y) : x = y := by
  have sep (s t : Q) (eq : ∀ f : Dual k Q, f s = f t) : s = t :=
    (evalEquiv k Q).injective (LinearMap.ext eq)
  exact FiniteDual.tensor_ext id id sep sep fun a b => h (toConv a) (toConv b)

/-- Every character of the finite convolution algebra is evaluation
at a group-like element. -/
theorem character_groupLike (χ : A →ₐ[k] k) :
    ∃ g : Q, IsGroupLikeElem k g ∧ ∀ a : A, χ a = a.ofConv g := by
  obtain ⟨g, hg⟩ := represented χ.toLinearMap
  change ∀ a : A, χ a = a.ofConv g at hg
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · simpa using (hg 1).symm
  · apply tensor_ext
    intro a b
    rw [← pair_mul, ← hg, map_mul, hg, hg, pair_tmul]

variable [Coalgebra.IsCocomm k Q]

/-- A finite cocommutative coalgebra over an algebraically closed field
is spanned by its group-likes if every `Δt = g ⊗ t + t ⊗ g` forces `t = 0`. -/
theorem span_groupLike [IsAlgClosed k]
    (primitive : ∀ g : Q, IsGroupLikeElem k g → ∀ t : Q,
      comul t = g ⊗ₜ[k] t + t ⊗ₜ[k] g → t = 0) :
    Submodule.span k {g : Q | IsGroupLikeElem k g} = ⊤ := by
  have : FiniteDimensional k A := (WithConv.linearEquiv k (Dual k Q)).symm.finiteDimensional
  have tangent (χ : A →ₐ[k] k) (d : Dual k A)
      (hd : ∀ a b, d (a*b) = χ a * d b + d a * χ b) : d = 0 := by
    obtain ⟨g,hg,eg⟩ := character_groupLike χ
    obtain ⟨t,et⟩ := represented d
    have ht : t = 0 := by
      apply primitive g hg
      apply tensor_ext
      intro a b
      rw [← pair_mul, ← et, hd, map_add, pair_tmul, pair_tmul, eg, eg, et, et]
    exact LinearMap.ext fun a => by simp [et, ht]
  by_contra hn
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  have ne : toConv f ≠ 0 := fun eq => hf (by simpa using congrArg WithConv.ofConv eq)
  obtain ⟨χ,hχ⟩ := character_separates tangent (toConv f) ne
  obtain ⟨g,hg,eg⟩ := character_groupLike χ
  apply hχ
  rw [eg]
  change f g ∈ (⊥ : Submodule k k)
  rw [← hf']
  exact ⟨g, Submodule.subset_span hg, rfl⟩

/-- A coderivation on a finite cocommutative coalgebra vanishes on
group-like elements in characteristic zero. -/
theorem coderivation_groupLike [CharZero k] (T : Q →ₗ[k] Q)
    (hT : ∀ x, comul (T x) = (T.lTensor Q) (comul x) + (T.rTensor Q) (comul x))
    (g : Q) (hg : IsGroupLikeElem k g) : T g = 0 := by
  have : FiniteDimensional k A := (WithConv.linearEquiv k (Dual k Q)).symm.finiteDimensional
  let e := WithConv.linearEquiv k (Dual k Q)
  let D := e.symm.toLinearMap ∘ₗ T.dualMap ∘ₗ e.toLinearMap
  have hd (a b : A) : D (a*b) = a • D b + b • D a := by
    simp only [smul_eq_mul]
    rw [mul_comm b]
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    change (a*b).ofConv (T x) = (a * D b).ofConv x + (D a * b).ofConv x
    rw [pair_mul, hT, map_add, pair_mul, pair_mul]
    induction comul (R := k) x with
    | tmul x y => rfl
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy, add_add_add_comm]
  let δ : Derivation k A A := Derivation.mk' D hd
  apply (evalEquiv k Q).injective
  apply LinearMap.ext
  intro f
  change f (T g) = f 0
  rw [map_zero]
  exact character_derivation_eq_zero δ (groupLikeCharacter g hg) (toConv f)

end CatLib.Tannaka
