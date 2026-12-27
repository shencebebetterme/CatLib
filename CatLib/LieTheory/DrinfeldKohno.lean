/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, ChordDiagram/DrinfeldKohno.
-/
module

public import CatLib.LieTheory.KZCurvature
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Data.Sym.Sym2

/-! # Universal residues of the Knizhnik–Zamolodchikov connection

The Drinfeld–Kohno Lie algebra is the universal Lie algebra of symmetric
residues subject to the disjointness and four-term relations. Its logarithmic
coefficients commute by the same calculation as for a concrete KZ connection.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.DrinfeldKohno

variable (R : Type*) [CommRing R] (ι : Type*)

/-- A chord joins two distinct labels, without an orientation. -/
abbrev Chord := {c : Sym2 ι // ¬c.IsDiag}

variable {ι} in
def chord (i j : ι) (h : i ≠ j) : Chord ι :=
  ⟨s(i,j), fun e => h (Sym2.mk_isDiag_iff.mp e)⟩

/-- The infinitesimal pure braid relations in the free Lie algebra on the chords: the bracket of
two chords on four distinct strands, and the bracket of a chord `ij` with the sum of the chords
`il` and `jl`, for three distinct strands `i`, `j`, `l`. -/
def relations : Set (FreeLieAlgebra R (Chord ι)) :=
  {x | ∃ (i j l m : ι) (hij : i ≠ j) (hlm : l ≠ m), i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧
    x = ⁅FreeLieAlgebra.of R (chord i j hij), FreeLieAlgebra.of R (chord l m hlm)⁆} ∪
  {x | ∃ (i j l : ι) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
    x = ⁅FreeLieAlgebra.of R (chord i j hij),
      FreeLieAlgebra.of R (chord i l hil) + FreeLieAlgebra.of R (chord j l hjl)⁆}

/-- The Lie ideal of the free Lie algebra on the chords that the infinitesimal pure braid
relations generate. -/
noncomputable def relationIdeal : LieIdeal R (FreeLieAlgebra R (Chord ι)) :=
  LieSubmodule.lieSpan R (FreeLieAlgebra R (Chord ι)) (relations R ι)

/-- The Lie algebra on chords modulo the infinitesimal braid relations. -/
abbrev Algebra := FreeLieAlgebra R (Chord ι) ⧸ relationIdeal R ι

variable {ι}

/-- The quotient homomorphism. -/
def mk : FreeLieAlgebra R (Chord ι) →ₗ⁅R⁆ Algebra R ι where
  toFun x := LieSubmodule.Quotient.mk (N := relationIdeal R ι) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

/-- The generator associated to an unordered pair. -/
def genChord (c : Chord ι) : Algebra R ι := mk R (FreeLieAlgebra.of R c)

/-- The generator associated to two distinct labels. -/
def gen (i j : ι) (h : i ≠ j) : Algebra R ι := genChord R (chord i j h)

variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The universal property, including independence from diagonal entries. -/
theorem existsUnique_lieHom (x : ι → ι → L) (hsymm : ∀ i j, i ≠ j → x i j = x j i)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m → ⁅x i j, x l m⁆ = 0)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ⁅x i j, x i l + x j l⁆ = 0) :
    ∃! φ : Algebra R ι →ₗ⁅R⁆ L,
      ∀ (i j : ι) (h : i ≠ j), φ (gen R i j h) = x i j := by
  classical
  let f : Chord ι → L := fun c => Sym2.lift ⟨fun i j => if i = j then 0 else x i j, fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp [h, h.symm, hsymm i j h]⟩ c.1
  have hf : ∀ i j (h : i ≠ j), f (chord i j h) = x i j := fun i j h => by
    simp [f, chord, h]
  have hker : relationIdeal R ι ≤ (FreeLieAlgebra.lift R f).ker := by
    refine LieSubmodule.lieSpan_le.mpr ?_
    rintro a (⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl⟩ | ⟨i, j, l, hij, hil, hjl, rfl⟩)
    · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
      simpa [hf] using hcomm i j l m hij hlm h1 h2 h3 h4
    · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
      simpa [hf] using h4T i j l hij hil hjl
  let φ : Algebra R ι →ₗ⁅R⁆ L :=
    { toLinearMap := (relationIdeal R ι).toSubmodule.liftQ (FreeLieAlgebra.lift R f).toLinearMap hker
      map_lie' := fun {a b} => by
        induction a using Submodule.Quotient.induction_on with | _ u => ?_
        induction b using Submodule.Quotient.induction_on with | _ v => ?_
        exact (FreeLieAlgebra.lift R f).map_lie u v }
  have hφ : ∀ i j (h : i ≠ j), φ (gen R i j h) = x i j :=
    fun i j h => (FreeLieAlgebra.lift_of_apply f _).trans (hf i j h)
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  have eq : ψ.comp (mk R) = φ.comp (mk R) := by
    apply FreeLieAlgebra.hom_ext
    rintro ⟨c, hc⟩
    induction c using Sym2.ind with
    | _ i j =>
      have h : i ≠ j := fun e => hc (Sym2.mk_isDiag_iff.mpr e)
      exact (hψ i j h).trans (hφ i j h).symm
  apply LieHom.ext
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ y => exact DFunLike.congr_fun eq y

variable [DecidableEq ι]

/-- The symmetric family of universal residues, zero on the diagonal. -/
def residue (i j : ι) : Algebra R ι := if h : i = j then 0 else gen R i j h

theorem residue_of_ne {i j : ι} (h : i ≠ j) : residue R i j = gen R i j h := dite_eq_right h

theorem residue_comm (i j : ι) : residue R i j = residue R j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  rw [residue_of_ne R h, residue_of_ne R h.symm]
  exact congrArg (genChord R) (Subtype.ext Sym2.eq_swap)

/-- Generators on four distinct strands commute. -/
theorem lie_residue_of_disjoint (i j l m : ι) (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) : ⁅residue R i j, residue R l m⁆ = 0 := by
  rw [residue_of_ne R hij, residue_of_ne R hlm, gen, gen, genChord, genChord,
    ← LieHom.map_lie]
  exact (LieSubmodule.Quotient.mk_eq_zero (N := relationIdeal R ι)).mpr
    (LieSubmodule.subset_lieSpan (Or.inl ⟨i, j, l, m, hij, hlm, hil, him, hjl, hjm, rfl⟩))

/-- The generator `t_ij` commutes with `t_il + t_jl`. -/
theorem lie_residue_add (i j l : ι) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ⁅residue R i j, residue R i l + residue R j l⁆ = 0 := by
  rw [residue_of_ne R hij, residue_of_ne R hil, residue_of_ne R hjl, gen, gen, gen,
    genChord, genChord, genChord, ← map_add, ← LieHom.map_lie]
  exact (LieSubmodule.Quotient.mk_eq_zero (N := relationIdeal R ι)).mpr
    (LieSubmodule.subset_lieSpan (Or.inr ⟨i, j, l, hij, hil, hjl, rfl⟩))

/-- The logarithmic KZ coefficients commute already in the universal Lie algebra. -/
theorem bracket_coefficient [Fintype ι] (z : ι → ℂ) (hz : Function.Injective z)
    {i j : ι} (hij : i ≠ j) :
    ⁅KZ.coefficient (residue ℂ) z i, KZ.coefficient (residue ℂ) z j⁆ = 0 := by
  apply KZ.bracket_zero _ (residue_comm ℂ) _ _ z hz hij
  · intro i j k l hij hil hkj hkl
    by_cases hik : i = k
    · subst k
      simp [residue]
    by_cases hjl : j = l
    · subst l
      simp [residue]
    exact lie_residue_of_disjoint ℂ i k j l hik hjl hij hil hkj hkl
  · intro i j k hij hik hjk
    rw [← lie_skew, residue_comm ℂ i j, residue_comm ℂ i k,
      lie_residue_add ℂ j k i hjk hij.symm hik.symm, neg_zero]

end CatLib.LieTheory.DrinfeldKohno
