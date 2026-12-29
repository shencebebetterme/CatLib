/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:16:55 +08:00
-/
module

public import CatLib.FusionRing.TraceBasis
public import CatLib.NumberTheory.FixedIntegers

/-! # Traces on an integral basis of size five

The unit coefficient can pair a basis with a permutation of itself
even when some other structure constants are negative. Cyclicity shows
that in the noncommutative case all traces are proportional on the
four nonunit basis vectors.

This gives an elementary approach to the two orders in Lemma 2.1 of
S. Palcoux, *Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical

namespace IntegralTraceBasis
variable {I A : Type*} [Ring A] (B : IntegralTraceBasis I A)
local notation "b" => B.basis
local notation "u" => B.unit
local notation "s" => B.dual

variable [Fintype I] (χ : A →+* ℂ) (nz : ∀ i : I, χ (B.basis i) ≠ 0)

variable (rank : Fintype.card I = 5)

include rank in
private theorem complement {i j : I} (hi : i ≠ u) (hj : j ≠ u) (ne : i ≠ j) :
    ∃ a c, a ≠ c ∧ univ \ {u,i,j} = {a,c} := by
  apply card_eq_two.mp
  rw [card_sdiff_of_subset (subset_univ _),card_univ,rank]
  have ni : u ≠ i := hi.symm
  have nj : u ≠ j := hj.symm
  simp [ni,nj,ne]

theorem expansion {i j a c : I} (ac : a ≠ c) (h : univ \ {u,s i,s j} = {a,c}) :
    B.bracket i j =
      B.basis.repr (B.bracket i j) a • b a + B.basis.repr (B.bracket i j) c • b c := by
  have e := (B.basis.sum_repr (B.bracket i j)).symm
  refine e.trans ?_
  rw [← sum_subset (subset_univ ({a,c} : Finset I)) ?_,sum_pair ac]
  intro k _ hk
  rw [← h] at hk
  simp only [mem_sdiff,mem_univ,true_and,not_not,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl <;> simp [B.off_unit,B.off_left,B.off_right]
include nz in
private theorem exists_two {i j a c : I} (ne : B.bracket i j ≠ 0)
    (ac : a ≠ c) (h : univ \ {u,s i,s j} = {a,c}) :
    B.basis.repr (B.bracket i j) a ≠ 0 ∧ B.basis.repr (B.bracket i j) c ≠ 0 := by
  let x := B.basis.repr (B.bracket i j) a
  let y := B.basis.repr (B.bracket i j) c
  have eq : B.bracket i j = x • b a + y • b c := B.expansion ac h
  have rel : (x : ℂ) * χ (b a) + (y : ℂ) * χ (b c) = 0 := by
    simpa only [map_add,zsmul_eq_mul,map_mul,map_intCast] using
      ((congrArg χ eq).symm.trans (B.kill χ i j))
  change x ≠ 0 ∧ y ≠ 0
  constructor
  · intro hx
    have hy : y = 0 := by simpa [hx,nz c] using rel
    exact ne (by rw [eq,hx,hy,zero_smul,zero_smul,add_zero])
  · intro hy
    have hx : x = 0 := by simpa [hy,nz a] using rel
    exact ne (by rw [eq,hx,hy,zero_smul,zero_smul,add_zero])

omit [Fintype I] in
theorem flip {i j : I} (ne : B.bracket i j ≠ 0) : B.bracket j i ≠ 0 := by
  exact fun h => ne (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)

include nz rank in
private theorem spread {i j k : I} (ne : B.bracket i j ≠ 0)
    (hk : k ≠ u) (ki : k ≠ i) : B.bracket k i ≠ 0 := by
  by_cases kj : k = j
  · exact kj.symm ▸ B.flip ne
  have hi : i ≠ u := by rintro rfl; simp [bracket,B.one] at ne
  have hj : j ≠ u := by rintro rfl; simp [bracket,B.one] at ne
  have ij : i ≠ j := by rintro rfl; simp [bracket] at ne
  have no {l : I} (hl : l ≠ u) : s l ≠ u :=
    fun e => hl (B.invol.injective (e.trans B.dual_unit.symm))
  obtain ⟨a,c,ac,h⟩ := B.complement rank (no hi) (no hj) (B.invol.injective.ne ij)
  have mem : s k ∈ ({a,c} : Finset I) := by
    rw [← h]
    simp [no hk,B.invol.injective.ne ki,B.invol.injective.ne kj]
  have nz' := B.exists_two χ nz ne ac h
  have nonzero : B.basis.repr (B.bracket i j) (s k) ≠ 0 := by
    rcases mem_insert.mp mem with e|e
    · exact e.symm ▸ nz'.1
    rw [mem_singleton] at e
    exact e.symm ▸ nz'.2
  intro zero
  rw [B.cycle,zero,map_zero,Finsupp.zero_apply] at nonzero
  exact nonzero rfl

variable (bad : ¬ IsMulCommutative A)

include bad nz rank

theorem nowhere_commute {i j : I} (hi : i ≠ u) (hj : j ≠ u) (ij : i ≠ j) :
    B.bracket i j ≠ 0 := by
  have h : ∃ a c, B.bracket a c ≠ 0 := by
    by_contra! h
    apply bad
    have l (i : I) : LinearMap.mulLeft ℤ (b i) = LinearMap.mulRight ℤ (b i) :=
      B.basis.ext fun j => sub_eq_zero.mp (h i j)
    refine ⟨⟨fun x y => ?_⟩⟩
    have k : LinearMap.mulLeft ℤ x = LinearMap.mulRight ℤ x :=
      B.basis.ext fun j => (DFunLike.congr_fun (l j) x).symm
    exact DFunLike.congr_fun k y
  obtain ⟨a,c,ac⟩ := h
  by_cases eq : i = a
  · subst a
    exact B.flip (B.spread χ nz rank ac hj ij.symm)
  exact B.flip (B.spread χ nz rank (B.spread χ nz rank ac hi eq) hj ij.symm)

theorem trace_ratio (T : A →+ ℂ) (cyc : ∀ x y, T (x * y) = T (y * x))
    {a c : I} (ha : a ≠ u) (hc : c ≠ u) :
    T (b a) * χ (b c) = T (b c) * χ (b a) := by
  by_cases ac : a = c
  · rw [ac]
  obtain ⟨i,j,ij,h⟩ := B.complement rank ha hc ac
  have back : univ \ {u,s (s i),s (s j)} = {a,c} := by
    rw [B.invol,B.invol,← h]
    ext k
    simp
    grind
  have disjoint (k : I) (hk : k ∈ ({i,j} : Finset I)) : s k ≠ u := by
    rw [← h] at hk
    exact fun z => (mem_sdiff.mp hk).2
      (mem_insert.mpr (.inl (B.invol.injective (z.trans B.dual_unit.symm))))
  have non := B.nowhere_commute χ nz rank bad (disjoint i (by simp))
    (disjoint j (by simp)) (B.invol.injective.ne ij)
  have xne := (B.exists_two χ nz non ac back).1
  let x := B.basis.repr (B.bracket (s i) (s j)) a
  let y := B.basis.repr (B.bracket (s i) (s j)) c
  have eq := B.expansion ac back
  have first : (x : ℂ) * T (b a) + (y : ℂ) * T (b c) = 0 := by
    have z : T (B.bracket (s i) (s j)) = 0 := by rw [bracket,map_sub,cyc,sub_self]
    rw [eq,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at z
    exact z
  have second : (x : ℂ) * χ (b a) + (y : ℂ) * χ (b c) = 0 := by
    have z := B.kill χ (s i) (s j)
    rw [eq,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at z
    exact z
  apply mul_left_cancel₀ (show (x : ℂ) ≠ 0 from Int.cast_ne_zero.mpr xne)
  linear_combination χ (b c) * first - T (b c) * second


theorem trace_formula (T : A →+ ℂ) (cyc : ∀ x y, T (x * y) = T (y * x))
    {a : I} (ha : a ≠ u) (x : A) :
    T x * χ (b a) = χ x * T (b a) +
      B.basis.repr x u * (T 1 * χ (b a) - T (b a)) := by
  have term (i : I) :
      T (b i) * χ (b a) = χ (b i) * T (b a) +
        B.basis.repr (b i) u * (T 1 * χ (b a) - T (b a)) := by
    rw [B.basis.repr_self_apply]
    by_cases e : i = u
    · rw [ite_eq_left e,e,B.one,map_one χ,Int.cast_one]; ring
    rw [ite_eq_right e,Int.cast_zero,zero_mul,add_zero,mul_comm (χ (b i))]
    exact B.trace_ratio χ nz rank bad T cyc e ha
  let L : A →+ ℂ :=
    (AddMonoidHom.mulRight (χ (b a))).comp T -
      (AddMonoidHom.mulRight (T (b a))).comp χ.toAddMonoidHom
  have z : L x = (B.basis.repr x u : ℂ) * (T 1 * χ (b a) - T (b a)) := by
    rw [← B.basis.sum_repr x, map_sum, B.basis.sum_repr]
    have t (i : I) : L (b i) = (B.basis.repr (b i) u : ℂ) *
        (T 1 * χ (b a) - T (b a)) :=
      sub_eq_iff_eq_add'.mpr (term i)
    simp_rw [map_zsmul,t,B.basis.repr_self_apply,zsmul_eq_mul]
    simp
  exact sub_eq_iff_eq_add'.mp z



theorem fixed (σ : ℂ ≃ₐ[ℚ] ℂ) (i : I) : σ (χ (b i)) = χ (b i) := by
  by_cases unit : i = u
  · rw [unit,B.one,map_one,map_one]
  obtain ⟨a,ha⟩ : (univ \ {u,s i} : Finset I).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (subset_univ _),card_univ,rank]
    have t : u ≠ s i := fun e => unit (B.invol.injective (e.symm.trans B.dual_unit.symm))
    simp [t]
  simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and,not_or] at ha
  let ψ := σ.toRingHom.comp χ
  have eq := B.trace_formula χ nz rank bad ψ.toAddMonoidHom
    (fun x y => by change ψ _ = ψ _; rw [map_mul,map_mul,mul_comm]) ha.1 (b a * b i)
  have zero := B.pair a (s i)
  rw [B.invol,ite_eq_right ha.2] at zero
  change ψ _ * _ = _ * ψ _ + _ at eq
  rw [zero,Int.cast_zero,zero_mul,add_zero,map_mul,map_mul] at eq
  have ap : ψ (b a) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (nz _)
  change ψ (b i) = _
  apply mul_left_cancel₀ (mul_ne_zero ap (nz a))
  linear_combination eq

theorem integral (i : I) : ∃ n : ℤ, (n : ℂ) = χ (b i) := by
  let := Module.Finite.of_basis B.basis
  exact integer_of_fixed_complex ((IsIntegral.of_finite ℤ (b i)).map χ.toIntAlgHom)
    (fun σ => B.fixed χ nz rank bad σ i)

end IntegralTraceBasis
end CatLib
