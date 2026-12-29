/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:29:10 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectGenerators

/-! # Short products for a minimal simple of dimension below two

The first two steps of the argument for Palcoux,
*Grothendieck rings of complex fusion categories, rank 5*, §11,
Lemma 11.1 (pp. 20–21). Multiplication by a simple of dimension below
two has no multiple edges. In rank five a dimension-minimizing one
must be self-dual, without assuming commutativity of the fusion rules.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
set_option quotPrecheck false
local notation "d" => (fun i : SimpleClass C => fusionFPDim ℂ i.rep)
local notation "N" => categoryRule ℂ C
local notation "δ" => fusionDualClass (C := C) ℂ

namespace SmallGenerator
local notation "L" => (categoryFusionSystem (C := C) ℂ)
open Finset

omit [Fintype (SimpleClass C)] in
theorem dim_unit : d o = 1 := by
  rw [show d o = _ from fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]

omit [Fintype (SimpleClass C)] in
theorem dim_dual (i : I) : d (δ i) = d i := by
  exact (fusionFPDim_iso ℂ (fusionDualClassRepIso ℂ i)).trans (fusionFPDim_dual_rep ℂ i)

theorem product (i j : I) : d i * d j = ∑ k, (N i j k : ℝ) * d k :=
  fusionFPDim_simple_character.2 i j

theorem dim_pos (i : I) : 0 < d i := fusionFPDim_simple_character.1 i

theorem multiplicity_le (i j k : I) : (N i j k : ℝ) * d k ≤ d i * d j := by
  rw [product]
  exact single_le_sum (fun l _ => mul_nonneg (Nat.cast_nonneg _) (dim_pos l).le) (mem_univ _)

/-- Multiplicity two would force each endpoint of the edge to have
strictly larger dimension than the other. -/
theorem binary {x : I} (small : d x < 2) (i j : I) : N x i j ≤ 1 := by
  by_contra! h
  have low : (2 : ℝ) ≤ N x i j := by exact_mod_cast h
  have lt : d j < d i := by
    have e := mul_le_mul_of_nonneg_right low (dim_pos j).le
    linarith [multiplicity_le x i j,mul_lt_mul_of_pos_right small (dim_pos i)]
  have upper := multiplicity_le (δ x) j i
  rw [(L).frobenius,dim_dual] at upper
  linarith [mul_le_mul_of_nonneg_right low (dim_pos i).le,
    mul_lt_mul_of_pos_right small (dim_pos j)]

/-- A single constituent carries the residual weight when there is
insufficient dimension for two nonunit terms. -/
private theorem single {x : I} (small : d x < 2)
    (minimal : ∀ j : I, j ≠ o → d x ≤ d j) (i : I)
    (s : Finset I) (noUnit : o ∈ s → N x i o = 0)
    (lo : 0 < ∑ j ∈ s, (N x i j : ℝ) * d j)
    (hi : ∑ j ∈ s, (N x i j : ℝ) * d j < 2 * d x) :
    ∃ y ∈ s, y ≠ o ∧ (∑ j ∈ s, (N x i j : ℝ) * d j) = d y ∧
      ∀ j ∈ s, N x i j = if y = j then 1 else 0 := by
  obtain ⟨y,hy,hn⟩ := exists_ne_zero_of_sum_ne_zero lo.ne'
  have one : N x i y = 1 := by
    have nz : N x i y ≠ 0 := by intro h; simp [h] at hn
    have := binary small i y
    omega
  have away : y ≠ o := by
    rintro rfl
    exact zero_ne_one ((noUnit hy).symm.trans one)
  have vanish (j : I) (hj : j ∈ s) (ne : j ≠ y) : N x i j = 0 := by
    by_contra nz
    have uy : j ≠ o := by rintro rfl; exact nz (noUnit hj)
    have eq : N x i j = 1 := by have := binary small i j; omega
    have le := single_le_sum (f := fun k => (N x i k : ℝ) * d k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (dim_pos k).le) (mem_erase.mpr ⟨ne,hj⟩)
    rw [← sum_erase_add _ _ hy,one,Nat.cast_one,one_mul] at hi
    rw [eq,Nat.cast_one,one_mul] at le
    linarith [minimal j uy,minimal y away]
  refine ⟨y,hy,away,?_,fun j hj => ?_⟩
  · rw [sum_eq_single_of_mem y hy (fun j hj ne => by rw [vanish j hj ne];simp),
      one,Nat.cast_one,one_mul]
  · split
    · subst j; exact one
    · rename_i ne; exact vanish j hj (Ne.symm ne)

/-- Remove a known term from a short product. -/
theorem remainder {x : I} (small : d x < 2)
    (minimal : ∀ j : I, j ≠ o → d x ≤ d j) (i a : I) (term : N x i a = 1)
    (unit : a = o ∨ N x i o = 0)
    (pos : d a < d x * d i) (lt : d x * d i < d a + 2 * d x) :
    ∃ y : I, y ≠ a ∧ y ≠ o ∧ d x * d i = d a + d y ∧
      ∀ j, N x i j = if a = j then 1 else if y = j then 1 else 0 := by
  have e := product x i
  rw [← add_sum_erase _ _ (mem_univ a),term,Nat.cast_one,one_mul] at e
  obtain ⟨y,m,n,u,h⟩ := single small minimal i (univ.erase a)
    (fun h => unit.resolve_left (mem_erase.mp h).1.symm) (by linarith) (by linarith)
  refine ⟨y,(mem_erase.mp m).1,n,by rw [e,u],?_⟩
  intro j
  by_cases ha : a = j
  · subst j; simp [term]
  rw [ite_eq_right ha]
  exact h j (mem_erase.mpr ⟨Ne.symm ha,mem_univ _⟩)

private theorem cyclic (i j k : I) : N i j k = N j (δ k) (δ i) := by
  have h := (L).assoc i j (δ k) o
  have inj : Function.Injective (δ) :=
    (show Function.Involutive (δ) from (L).dual_dual).injective
  simpa [(L).dual_one,inj.eq_iff] using h

private theorem adjoint {x : I} (small : d x < 2) (lo : 1 < d x)
    (minimal : ∀ j : I, j ≠ o → d x ≤ d j) :
    ∃ y : I, y ≠ o ∧ δ y = y ∧ d y = d x ^ 2 - 1 ∧
      ∀ j, N x (δ x) j = if o = j then 1 else if y = j then 1 else 0 := by
  obtain ⟨y,_,ny,eq,f⟩ := remainder small minimal (δ x) o
    (by simp [(L).dual_one]) (.inl rfl) (by rw [dim_dual,dim_unit];nlinarith)
    (by rw [dim_dual,dim_unit];nlinarith)
  rw [dim_dual,dim_unit] at eq
  refine ⟨y,ny,?_,by nlinarith,f⟩
  have e := cyclic x (δ x) y
  rw [(L).frobenius,f,f] at e
  have n : o ≠ δ y := by
    intro h
    have g := congrArg (δ) h
    rw [(L).dual_dual,fusionDualClass_unit] at g
    exact ny g.symm
  by_contra ne
  simp [n,Ne.symm ne] at e

/-- A minimal nonunit of dimension below two is self-dual. If not,
the square is simple. The two adjoint products would have distinct
self-dual nonunit terms, requiring a sixth label. -/
theorem self_dual (rank : Fintype.card (SimpleClass C) = 5)
    {x : I} (small : d x < 2) (lo : 1 < d x)
    (minimal : ∀ j : I, j ≠ o → d x ≤ d j) : δ x = x := by
  by_contra ne
  have dx := dim_dual x
  obtain ⟨y,ny,sy,dy,fy⟩ := adjoint small lo minimal
  obtain ⟨z,nz,sz,dz,fz⟩ := adjoint (x := δ x) (dx ▸ small) (dx ▸ lo)
    (by rw [dx]; exact minimal)
  rw [dx] at dz
  simp only [(L).dual_dual] at fz
  have pos : 0 < d x * d x := mul_pos (dim_pos _) (dim_pos _)
  obtain ⟨a,_,na,da,fa⟩ := single small minimal x univ
    (by simp [(L).dual_one,Ne.symm ne]) (by rw [← product];exact pos)
    (by rw [← product];nlinarith)
  rw [← product] at da
  have sq (j : I) : N x x j = if a = j then 1 else 0 := fa j (mem_univ _)
  have diff : z ≠ y := by
    rintro rfl
    have h := (L).assoc (δ x) x x x
    have cross (u : I) : N u x x = N x (δ x) (δ u) := cyclic u x x
    have one : ∑ u, N x x u * N (δ x) u x = 1 := by simp [(L).frobenius,sq]
    rw [one,← add_sum_erase _ _ (mem_univ o)] at h
    have le := single_le_sum (f := fun u => N (δ x) x u * N u x x)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨nz,mem_univ _⟩)
    have first : N (δ x) x o * N o x x = 1 := by simp [(L).one_left,fz]
    have second : N (δ x) x z * N z x x = 1 := by simp [cross,fy,fz,sz]
    rw [first] at h
    rw [second] at le
    omega
  have nx : x ≠ o := by intro e; exact ne (by rw [e,fusionDualClass_unit])
  have nd : δ x ≠ o := by
    intro e
    rw [e,dim_unit] at dx
    linarith
  have apart (i : I) (si : δ i = i) : i ≠ x ∧ i ≠ δ x := by
    constructor
    · rintro rfl
      exact ne si
    · rintro rfl
      rw [(L).dual_dual] at si
      exact ne si.symm
  have ay : a ≠ y := by rintro rfl; nlinarith
  have az : a ≠ z := by rintro rfl; nlinarith
  have ax : a ≠ x := by rintro rfl; nlinarith
  have ad : a ≠ δ x := by rintro rfl; nlinarith
  have six := card_le_univ ({a,z,y,δ x,x,o} : Finset I)
  simp [card_insert_of_notMem,ay,az,ax,ad,na,diff,ny,nz,nd,nx,ne,
    (apart y sy).1,(apart y sy).2,(apart z sz).1,(apart z sz).2,rank] at six

end SmallGenerator
end CatLib.RankFive
