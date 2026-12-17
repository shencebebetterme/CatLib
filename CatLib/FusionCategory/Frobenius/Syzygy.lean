/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:11:15 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! # Iterating projective presentations in a class closed under syzygies

Keep the chosen projective terms visible. This allows a resolution in
an ambient abelian category to retain additional finiteness properties
that are only known for particular presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Syzygy
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] {S : C → Prop}
    {F : Subtype S → C} (π : ∀ z, F z ⟶ z.val) (h : ∀ z, S (kernel (π z)))
    (Z : Subtype S)

/-- The initial object and the successive kernels. -/
def stage : ℕ → Subtype S
  | 0 => Z
  | n + 1 => ⟨kernel (π (stage n)), h _⟩

local notation "A" => stage π h Z

/-- The next presentation followed by the kernel inclusion. -/
def d (n : ℕ) : F (A (n+1)) ⟶ F (A n) :=
  π (A (n+1)) ≫ kernel.ι (π (A n))

theorem d_comp (n : ℕ) : d π h Z (n + 1) ≫ d π h Z n = 0 := by
  unfold d
  rw [Category.assoc, kernel.condition_assoc, zero_comp, comp_zero]

def complex : ChainComplex C ℕ :=
  ChainComplex.of (fun n => F (A n)) (d π h Z) (d_comp π h Z)

variable [∀ z, Epi (π z)]

theorem exact_π (n : ℕ) :
    (ShortComplex.mk (d π h Z n) (π (A n)) (by simp [d])).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  change Epi (kernel.lift (π (A n)) (d π h Z n) _)
  have e : kernel.lift (π (A n)) (d π h Z n) (by simp [d]) = π (A (n + 1)) := by
    apply (cancel_mono (kernel.ι _)).mp
    rw [kernel.lift_ι]
    rfl
  rw [e]
  infer_instance

theorem exactAt_succ (n : ℕ) : (complex π h Z).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', complex,
    ChainComplex.of, ChainComplex.of_d]
  let φ : ShortComplex.mk (d π h Z (n + 1)) (π (A (n + 1))) (by simp [d]) ⟶
      ShortComplex.mk (d π h Z (n + 1)) (d π h Z n) (d_comp π h Z n) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι (π (A n))
      comm₂₃ := by simp [d] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (exact_π π h Z _)

/-- The resolution with the chosen presentation in every degree. -/
def resolution (proj : ∀ z, Projective (F z)) : ProjectiveResolution Z.val where
  complex := complex π h Z
  projective n := proj (A n)
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨π Z, by simp [complex, ChainComplex.of.d, d, stage]⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exact_π π h Z 0, by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [complex, ChainComplex.of.d]) (by simp [stage])
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply exactAt_succ
      · apply ChainComplex.exactAt_succ_single_obj⟩

end CatLib.Syzygy
