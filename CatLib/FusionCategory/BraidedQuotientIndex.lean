/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:51:15 +08:00
-/
module

public import CatLib.FusionCategory.EtaleCharacters
public import CatLib.FusionCategory.TransparentAlgebras
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # Counting comparison triangles by quotient index

The number of arrows to a given quotient is bounded by the index of
the source quotient. Equality means that the target functor trivializes
the induced algebra of the source. Every weakly terminal quotient attains
all these bounds. In particular its own index counts its automorphisms,
so a terminal quotient can only be an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory TensorFunctor
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

universe s u v w
variable {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]

section Adjunction
variable {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R)
    [a.IsMonoidal] {A : Mon C} (et : IsEtaleAlgebraObject A.X)

include a et

/-- The induced algebra of a weakly terminal quotient receives precisely
FPdim(A) algebra maps from every transparent étale algebra A. -/
theorem IsWeaklyTerminalBraidedQuotient.card_hom_induced [CharZero k] [F.Linear k]
    (h : IsWeaklyTerminalBraidedQuotient k F) (tr : ∀ X, Centralizes X A.X) :
    (Nat.card (A ⟶ R.mapMon.obj (Mon.trivial D)) : ℝ) = fusionFPDim k A.X :=
  (card_hom_induced_eq_iff a et).mpr (h.etale_kernel et tr)

end Adjunction

namespace BraidedQuotient

variable [CharZero k] (T Q : BraidedQuotient.{s} k C)

/-- An arrow of the quotient category is specified by an actual map
between the two induced algebras. -/
def homEquiv : (T ⟶ Q) ≃ (T.algebra ⟶ Q.algebra) :=
  (Functor.FullyFaithful.ofFullyFaithful (induced k C)).homEquiv

instance : Finite (T ⟶ Q) := by
  have : Finite (T.algebra ⟶ Q.algebra) :=
    finite_hom_induced (A := T.algebra) Q.adj (induced_condensable (k := k) T.adj).1
  exact Finite.of_equiv _ (homEquiv T Q).symm

omit [CharZero k] in
/-- The index of the quotient is the dimension of its induced unit. -/
theorem fpDim_algebra :
    fusionFPDim k T.algebra.X = fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := T.D) k := by
  change fusionFPDim k (T.R.obj (𝟙_ T.D)) = _
  rw [T.dominant.fusionFPDim_rightAdjoint k T.adj,fusionFPDim_unit,mul_one]

/-- A universal upper bound for comparison arrows, with no condition on
the receiving quotient. -/
theorem card_hom_le :
    (Nat.card (T ⟶ Q) : ℝ) ≤ fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := T.D) k := by
  rw [Nat.card_congr (homEquiv T Q),← T.fpDim_algebra]
  exact card_hom_induced_le (A := T.algebra) Q.adj (induced_condensable (k := k) T.adj).1

/-- The bound is sharp exactly when the second quotient trivializes
the first induced algebra. -/
theorem card_hom_eq_iff :
    (Nat.card (T ⟶ Q) : ℝ) = fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := T.D) k ↔
      tensorKernel Q.F T.algebra.X := by
  rw [Nat.card_congr (homEquiv T Q),← T.fpDim_algebra]
  exact card_hom_induced_eq_iff (A := T.algebra) Q.adj (induced_condensable (k := k) T.adj).1

variable {Q}

/-- Weakly terminal quotients attain all comparison bounds. -/
theorem card_hom (h : IsWeaklyTerminalBraidedQuotient k Q.F) :
    (Nat.card (T ⟶ Q) : ℝ) = fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := T.D) k := by
  rw [Nat.card_congr (homEquiv T Q),← T.fpDim_algebra]
  exact h.card_hom_induced (A := T.algebra) Q.adj (induced_condensable (k := k) T.adj).1
    (induced_transparent T.adj)

/-- Endomorphisms of a braided quotient are exactly its automorphisms. -/
def endEquivAut : (T ⟶ T) ≃ Aut T where
  toFun f := let := isIso_end f; .of (asIso f)
  invFun e := e.asIso.hom
  left_inv _ := rfl
  right_inv _ := Aut.ext (Iso.ext rfl)

/-- A weakly terminal quotient has as many automorphisms as its index. -/
theorem card_aut (h : IsWeaklyTerminalBraidedQuotient k T.F) :
    (Nat.card (Aut T) : ℝ) = fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := T.D) k := by
  rw [← Nat.card_congr T.endEquivAut]
  exact T.card_hom h

/-- Every outgoing comparison from a weakly terminal quotient is invertible. -/
theorem isIso_of_weaklyTerminal (h : IsWeaklyTerminalBraidedQuotient k T.F)
    (f : T ⟶ Q) : IsIso f := by
  induction f using Quotient.inductionOn with
  | _ t => exact t.isIso_iff.mpr (h.isEquivalence t.dominant)

/-- Any two comparisons out of a weakly terminal quotient differ by a
unique automorphism of the receiving quotient. -/
theorem unique_post_automorphism (h : IsWeaklyTerminalBraidedQuotient k T.F)
    (f g : T ⟶ Q) : ∃! e : Aut Q, f ≫ e.asIso.hom = g := by
  have := T.isIso_of_weaklyTerminal h f
  have := T.isIso_of_weaklyTerminal h g
  refine ⟨.of ((asIso f).symm ≪≫ asIso g),by simp,?_⟩
  intro e he
  exact Aut.ext (Iso.ext ((cancel_epi f).mp (by simpa using he)))

variable (Q : BraidedQuotient.{max u v} k C)

/-- Weak terminality is equivalent to attaining every comparison bound. -/
theorem weaklyTerminal_iff_card_hom :
    IsWeaklyTerminalBraidedQuotient k Q.F ↔ ∀ T : BraidedQuotient.{max u v} k C,
      (Nat.card (T ⟶ Q) : ℝ) = fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := T.D) k := by
  refine ⟨fun h T => T.card_hom h,fun h => (weaklyTerminal_iff Q).mpr fun T => ?_⟩
  have pos := fusionFPDim_pos_of_nonzero k T.algebra.X
    (induced_condensable (k := k) T.adj).not_isZero
  rw [T.fpDim_algebra,← h T,Nat.cast_pos] at pos
  exact (Nat.card_pos_iff.mp pos).1

/-- A weakly terminal quotient is terminal precisely in the case of
index one. In general its comparison arrows need not be unique. -/
theorem terminal_iff :
    Nonempty (IsTerminal Q) ↔ IsWeaklyTerminalBraidedQuotient k Q.F ∧ Q.F.IsEquivalence := by
  have dim (T : BraidedQuotient.{max u v} k C) :=
    lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k T.D)
  rw [isEquivalence_iff_globalFPDim_of_dominant k Q.F Q.dominant]
  constructor
  · rintro ⟨e⟩
    have h := (weaklyTerminal_iff Q).mpr fun T => ⟨e.from T⟩
    have one : Nat.card (Q ⟶ Q) = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨e.from Q,fun _ => e.hom_ext _ _⟩
    have c := Q.card_hom h
    rw [one,Nat.cast_one] at c
    exact ⟨h,(div_eq_one_iff_eq (dim Q).ne').mp c.symm⟩
  rintro ⟨h,e⟩
  have all (T : BraidedQuotient.{max u v} k C) : ∃ f : T ⟶ Q, ∀ g, g = f := by
    have eq := le_antisymm (e.trans_le (h.dimension_le T.dominant))
      (globalFPDim_le_of_dominant k T.F T.dominant)
    have c := T.card_hom h
    rw [eq,div_self (dim T).ne'] at c
    exact Nat.card_eq_one_iff_exists.mp (by exact_mod_cast c)
  choose f hf using all
  exact ⟨IsTerminal.ofUniqueHom f hf⟩

end BraidedQuotient
end CatLib
