/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:22:21 +08:00
-/
module

public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.MaximalCondensation
public import CatLib.FusionRing.Grading.PrimePower
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.RelSeries

/-! # Relative indices of connected étale algebras

The quotient of dimensions along an algebra embedding is the dimension
of the corresponding relative algebra. In particular it is an algebraic
integer, and a proper extension has index at least two.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory LocalModules
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

/-- The relative dimension, used for comparable classes. -/
def fpIndex (x y : CondensableAlgebraClass k C) : ℝ := y.fpDim / x.fpDim

theorem one_le_fpDim (x : CondensableAlgebraClass k C) : 1 ≤ x.fpDim :=
  fpDim_bot.symm.le.trans (strictMono_fpDim.monotone (show ⊥ ≤ x from bot_le))

theorem fpDim_pos (x : CondensableAlgebraClass k C) : 0 < x.fpDim :=
  zero_lt_one.trans_le (one_le_fpDim x)

@[simp] theorem fpIndex_self (x : CondensableAlgebraClass k C) : x.fpIndex x = 1 :=
  div_self x.fpDim_pos.ne'

omit [IsAlgClosed k] in
@[simp] theorem fpIndex_bot (x : CondensableAlgebraClass k C) : fpIndex ⊥ x = x.fpDim := by
  rw [fpIndex,fpDim_bot,div_one]

/-- Multiplicativity is independent of the choice of intermediate algebra
or of any of its embeddings. -/
theorem fpIndex_mul (x y z : CondensableAlgebraClass k C) :
    x.fpIndex y * y.fpIndex z = x.fpIndex z := by
  rw [fpIndex,fpIndex,fpIndex,mul_comm,div_mul_div_cancel₀ y.fpDim_pos.ne']

variable {x y : CondensableAlgebraClass k C}

theorem fpIndex_eq_one_iff (h : x ≤ y) : x.fpIndex y = 1 ↔ x = y := by
  rw [fpIndex,div_eq_one_iff_eq x.fpDim_pos.ne']
  exact ⟨fun e => h.eq_or_lt.resolve_right fun t => (strictMono_fpDim t).ne e.symm,
    fun e => congrArg fpDim e.symm⟩

/-- Every algebra embedding realizes the same index in the local category. -/
theorem fpIndex_of {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    (f : A ⟶ B) [IsMonHom f] :
    letI := ha.1.1
    letI := hb.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    (of ha).fpIndex (of hb) = fusionFPDim k (fromExtension f).X := by
  let := ha.1.1
  let := hb.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  exact (div_eq_iff (fpDim_pos (of ha)).ne').mpr
    ((fpDim_carrier k A ha (fromExtension f).X).trans (mul_comm _ _))

private theorem index_properties (h : x ≤ y) :
    IsIntegral ℤ (x.fpIndex y) ∧ (x.fpIndex y = 1 ∨ 2 ≤ x.fpIndex y) := by
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro A B h
  obtain ⟨f⟩ := h
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  let := ha.1.1
  let := hb.1.1
  let := braidedFusion k A.obj.X ha
  let := (braidedFusion k A.obj.X ha).rigid
  let L := fromExtension f.hom.hom
  have c := fromExtension_connectedEtale k A.obj.X f.hom.hom hb
  change IsIntegral ℤ (fpIndex (of ha) (of hb)) ∧
    (fpIndex (of ha) (of hb) = 1 ∨ 2 ≤ fpIndex (of ha) (of hb))
  rw [fpIndex_of ha hb f.hom.hom]
  refine ⟨fusionFPDim_isIntegral k L.X,?_⟩
  by_cases p : Nonempty (Mon.trivial (LocalModules A.obj.X) ≅ Mon.mk L.X)
  · obtain ⟨i⟩ := p
    exact Or.inl ((fusionFPDim_iso k ((Mon.forget _).mapIso i.symm)).trans (fusionFPDim_unit k))
  exact Or.inr (two_le_fusionFPDim_of_nontrivial_algebra k L.X c.not_isZero p)

theorem fpIndex_isIntegral (h : x ≤ y) : IsIntegral ℤ (x.fpIndex y) :=
  (index_properties h).1

theorem two_le_fpIndex (h : x < y) : 2 ≤ x.fpIndex y :=
  (index_properties h.le).2.resolve_left ((fpIndex_eq_one_iff h.le).not.mpr h.ne)

/-- Whenever both algebra dimensions are natural numbers, the first
divides the second. No integrality assumption on the ambient category
is needed. -/
theorem fpDim_dvd (h : x ≤ y) {m n : ℕ} (a : x.fpDim = m) (b : y.fpDim = n) : m ∣ n := by
  have hn : m ≠ 0 := fun e => x.fpDim_pos.ne' (by rw [a,e,Nat.cast_zero])
  apply dvd_of_integral_natCast_div (K := ℝ) hn
  rw [← a,← b]
  exact fpIndex_isIntegral h

/-- Every proper extension at least doubles the dimension. -/
theorem two_mul_fpDim_le (h : x < y) : 2 * x.fpDim ≤ y.fpDim :=
  (le_div_iff₀ x.fpDim_pos).mp (two_le_fpIndex h)

/-- Bound by the ambient dimension from the category of right modules. -/
theorem fpDim_le_global (x : CondensableAlgebraClass k C) :
    x.fpDim ≤ fusionGlobalFPDim (C := C) k := by
  refine Quotient.inductionOn x ?_
  intro A
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  let := ha.1.1
  let := RightModules.rigid k A.obj.X ha.1.2
  let := RightModules.fusion k A.obj.X ha
  have b := one_le_fusionGlobalFPDim k (RightModules A.obj.X)
  rw [RightModules.globalFPDim k A.obj.X ha] at b
  exact (one_le_div (fpDim_pos (of ha))).mp b

/-- Multiplicativity for an arbitrary finite sequence, including repeated
classes. The identity is numerical and does not require chosen algebra maps. -/
theorem prod_fpIndex {n : ℕ} (x : Fin (n+1) → CondensableAlgebraClass k C) :
    ∏ i : Fin n, (x i.castSucc).fpIndex (x i.succ) = (x 0).fpIndex (x (Fin.last n)) := by
  let d (i : Fin (n+1)) := (x i).fpDim
  have pos (i : Fin (n+1)) : d i ≠ 0 := (x i).fpDim_pos.ne'
  change ∏ i : Fin n, d i.succ / d i.castSucc = d (Fin.last n) / d 0
  rw [Finset.prod_div_distrib, div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pos i.castSucc) (pos 0), mul_comm, ← Fin.prod_univ_succ d, mul_comm, ← Fin.prod_univ_castSucc d]

variable (p : LTSeries (CondensableAlgebraClass k C))

/-- A strict chain of length n has relative index at least 2ⁿ. -/
theorem pow_length_le_fpIndex : 2 ^ p.length ≤ p.head.fpIndex p.last := by
  change 2 ^ p.length ≤ (p 0).fpIndex (p (Fin.last p.length))
  rw [← prod_fpIndex]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => (zero_le_two : (0 : ℝ) ≤ 2))
    (fun i _ => two_le_fpIndex (p.step i))

/-- The dimension after `n` strict extensions is at least `2^n` times
the initial dimension. -/
theorem chain_growth (c : ℕ → CondensableAlgebraClass k C) {n : ℕ}
    (h : ∀ i, i < n → c i < c (i + 1)) :
    2 ^ n * (c 0).fpDim ≤ (c n).fpDim := by
  let q : LTSeries (CondensableAlgebraClass k C) := ⟨n, fun i => c i, fun i => h i i.isLt⟩
  exact (le_div_iff₀ (c 0).fpDim_pos).mp (pow_length_le_fpIndex q)

/-- A uniform bound on the length of every strict tower, in arbitrary
characteristic. -/
theorem chain_bound (c : ℕ → CondensableAlgebraClass k C) {n : ℕ}
    (h : ∀ i, i < n → c i < c (i + 1)) :
    2 ^ n ≤ fusionGlobalFPDim (C := C) k :=
  (le_mul_of_one_le_right (by positivity) (one_le_fpDim _)).trans
    ((chain_growth c h).trans (fpDim_le_global _))

/-- The algebra embedding order has finite Krull dimension, even without a
finiteness hypothesis on the set of algebra classes. -/
theorem finiteDimensionalOrder : FiniteDimensionalOrder (CondensableAlgebraClass k C) := by
  apply not_infiniteDimensionalOrder_iff.mp
  intro inf
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (fusionGlobalFPDim (C := C) k) one_lt_two
  obtain ⟨q,hq⟩ := inf.exists_relSeries_with_length n
  apply hn.not_ge
  rw [← hq]
  exact (pow_length_le_fpIndex q).trans ((div_le_self (fpDim_pos q.last).le
    (one_le_fpDim q.head)).trans (fpDim_le_global q.last))

/-- Strictly increasing chains of connected étale algebras terminate. -/
theorem wellFoundedGT : WellFoundedGT (CondensableAlgebraClass k C) := by
  let := finiteDimensionalOrder (k := k) (C := C)
  exact SetRel.IsWellFounded.inv_of_finiteDimensional
    {(a,b) : CondensableAlgebraClass k C × CondensableAlgebraClass k C | a < b}

/-- The same bound also precludes infinite strictly decreasing chains. -/
theorem wellFoundedLT : WellFoundedLT (CondensableAlgebraClass k C) := by
  let := finiteDimensionalOrder (k := k) (C := C)
  exact SetRel.IsWellFounded.of_finiteDimensional
    {(a,b) : CondensableAlgebraClass k C × CondensableAlgebraClass k C | a < b}

/-- Every connected étale algebra embeds in a maximal one, with no
semisimplicity assumption on the Drinfeld center. -/
theorem exists_maximal_ge (x : CondensableAlgebraClass k C) :
    ∃ y, x ≤ y ∧ IsMax y := by
  obtain ⟨y,hy,h⟩ := (wellFoundedGT (k := k) (C := C)).has_min (Set.Ici x) ⟨x,Set.self_mem_Ici⟩
  have e : x ≤ y := Set.mem_Ici.mp hy
  refine ⟨y,e,?_⟩
  intro z hz
  by_contra n
  exact h z (Set.mem_Ici.mpr (e.trans hz)) (lt_of_le_not_ge hz n)

/-- Starting from a specified first algebra, one can always continue
condensation to a completely anisotropic local category. -/
theorem exists_anisotropic_extension {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    ∃ (B : C) (_ : MonObj B) (hb : IsConnectedEtaleAlgebraObject k B),
      (∃ f : A ⟶ B, IsMonHom f) ∧
      letI := hb.1.1
      letI := braidedFusion k B hb
      letI := (braidedFusion k B hb).rigid
      IsCompletelyAnisotropic k (LocalModules B) := by
  obtain ⟨b,l,m⟩ := exists_maximal_ge (of ha)
  revert l m
  refine Quotient.inductionOn b ?_
  intro B l m
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  exact ⟨B.obj.X,B.obj.mon,hb,(of_le_of_iff ha hb).mp l,
    (anisotropic_iff_maximal k B.obj.X hb).mpr m⟩

end CatLib.CondensableAlgebraClass
