/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:32:49 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectPowers
public import CatLib.Classification.RankFive.SmallProducts
public import CatLib.Models.RankFive.Verification

/-! # The five-vertex path and the even SU(2) level-nine rules

In the small-dimension branch of Palcoux,
*Grothendieck rings of complex fusion categories, rank 5*, §11,
Lemma 11.1 (pp. 20–21), one can work directly with the five labels.
The generator is self-dual, so the graph is undirected. Exits from
proper sets of vertices and the Perron equations determine each edge.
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

local notation "T" => table Model.adjointSU2Level9

/-- The generator row determines the rest of the multiplication table
successively in the order of labels 0, 4, 1, 3, 2. -/
private theorem path_unique {t : FusionTable 5} {b : Fin 5 → Fin 5}
    (h : t.Laws 0 b) (row : ∀ i j, t 4 i j = T 4 i j) : t = T := by
  have ht := table_laws Model.adjointSU2Level9
  have zero (i j) : t 0 i j = T 0 i j := (h.leftUnit i j).trans (ht.leftUnit i j).symm
  have step (a p q : Fin 5)
      (ha : ∀ i j, t a i j = T a i j) (hp : ∀ i j, t p i j = T p i j)
      (edge : ∀ i, T 4 a i = (if p = i then 1 else 0) + if q = i then 1 else 0) :
      ∀ i j, t q i j = T q i j := by
    intro i j
    have eq : ∑ l, T 4 a l * t l i j = ∑ l, T 4 a l * T l i j := by
      simp_rw [← row a]
      rw [h.assoc]
      simp_rw [ha,row]
      exact (ht.assoc 4 a i j).symm
    simpa [edge,add_mul,sum_add_distrib,hp] using eq
  have one := step 4 0 1 row zero (by decide)
  have three := step 1 4 3 one row (by decide)
  have two := step 3 1 2 three one (by decide)
  funext i j k
  fin_cases i
  · exact zero _ _
  · exact one _ _
  · exact two _ _
  · exact three _ _
  · exact row _ _

private theorem path_labels (rank : Fintype.card (SimpleClass C) = 5)
    {x y z w : I} (nx : x ≠ o) (ny : y ≠ o) (yx : y ≠ x)
    (nz : z ≠ o) (zx : z ≠ x) (zy : z ≠ y)
    (nw : w ≠ o) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :
    ∃ e : Fin 5 ≃ I, e 0 = o ∧ e 4 = x ∧ e 1 = y ∧ e 3 = z ∧ e 2 = w := by
  let f : Fin 5 → I := ![o,y,w,z,x]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,nx,ny,nz,nw,yx,zx,zy,wx,wy,wz,
      Ne.symm nx,Ne.symm ny,Ne.symm nz,Ne.symm nw,Ne.symm yx,Ne.symm zx,
      Ne.symm zy,Ne.symm wx,Ne.symm wy,Ne.symm wz]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [rank]⟩)
  exact ⟨e,rfl,rfl,rfl,rfl,rfl⟩

/-- A minimal nonunit of dimension below two determines the full rule. -/
theorem path_table (rank : Fintype.card (SimpleClass C) = 5)
    (perfect : Subsingleton (Skeleton C)ˣ) {x : I} (nx : x ≠ o) (small : d x < 2)
    (minimal : ∀ j : I, j ≠ o → d x ≤ d j) :
    ∃ e : Fin 5 ≃ I, e 4 = x ∧ categoryTable ℂ e = T := by
  have lo := perfect_one_lt perfect x nx
  have sd := self_dual rank small lo minimal
  have swap (i j : I) : N x i j = N x j i := by simpa only [sd] using (L).frobenius x j i
  have unit (j : I) : N x o j = if x = j then 1 else 0 := (L).one_right _ _
  obtain ⟨y,_,ny,dxy,fx⟩ := remainder small minimal x o
    (by simp [(L).dual_one,sd]) (.inl rfl)
    (by rw [dim_unit]; nlinarith) (by rw [dim_unit]; nlinarith)
  rw [dim_unit] at dxy
  have yx : y ≠ x := by
    intro same
    obtain ⟨a,ha,b,hb,nz⟩ := perfect_exit rank perfect x nx {o,x}
      (by simp) (by simp [Ne.symm nx])
    simp at ha hb
    rcases ha with ha | ha <;> subst a <;> simp [unit,fx,same,Ne.symm hb.1,Ne.symm hb.2] at nz
  obtain ⟨z,zx,nz,dyz,fy⟩ := remainder small minimal y x
    (by rw [swap,fx];simp [Ne.symm ny]) (.inr (by simp [swap y o,unit,Ne.symm yx]))
    (by nlinarith [perfect_one_lt perfect y ny])
    (by nlinarith [mul_lt_mul_of_pos_left (show d y < 3 by nlinarith) (dim_pos x)])
  have zy : z ≠ y := by
    intro same
    obtain ⟨a,ha,b,hb,ne⟩ := perfect_exit rank perfect x nx {o,x,y}
      (by simp) (by simp [Ne.symm nx,Ne.symm ny,Ne.symm yx])
    simp at ha hb
    rcases ha with ha | ha | ha <;> subst a <;>
      simp [unit,fx,fy,same,Ne.symm hb.1,Ne.symm hb.2.1,Ne.symm hb.2.2] at ne
  obtain ⟨a,ha,w,hw,ne⟩ := perfect_exit rank perfect x nx {o,x,y,z}
    (by simp) (by simp [Ne.symm nx,Ne.symm ny,Ne.symm yx,Ne.symm nz,Ne.symm zx,Ne.symm zy])
  simp at ha hw
  obtain ⟨nw,wx,wy,wz⟩ := hw
  have aw : N x z w = 1 := by
    rcases ha with ha | ha | ha | ha <;> subst a
    · simp [unit,Ne.symm wx] at ne
    · simp [fx,Ne.symm nw,Ne.symm wy] at ne
    · simp [fy,Ne.symm wx,Ne.symm wz] at ne
    · have := binary small z w;omega
  obtain ⟨e,eu,ex,ey,ez,ew⟩ := path_labels rank nx ny yx nz zx zy nw wx wy wz
  have dz : d x * d z = d y + (N x z z : ℝ) * d z + d w := by
    rw [product,← Equiv.sum_comp e,Fin.sum_univ_five,eu,ex,ey,ez,ew]
    rw [swap z o,swap z x,swap z y]
    simp [unit,fx,fy,aw,Ne.symm zx,Ne.symm nz,Ne.symm zy,add_comm,add_left_comm,add_assoc]
  have zz : N x z z = 0 := by
    by_contra n
    have h : N x z z = 1 := by have := binary small z z;omega
    rw [h,Nat.cast_one,one_mul] at dz
    have ezy : d z < d y + d x := by
      nlinarith [mul_lt_mul_of_pos_right small (dim_pos y)]
    linarith [mul_lt_mul_of_pos_right small (dim_pos z),minimal w nw]
  rw [zz,Nat.cast_zero,zero_mul,add_zero] at dz
  have dw : d x * d w = d z + (N x w w : ℝ) * d w := by
    rw [product,← Equiv.sum_comp e,Fin.sum_univ_five,eu,ex,ey,ez,ew]
    rw [swap w o,swap w x,swap w y,swap w z]
    simp [unit,fx,fy,aw,Ne.symm wx,Ne.symm nw,Ne.symm wy,Ne.symm wz,add_comm]
  have ww : N x w w = 1 := by
    by_contra n
    have h : N x w w = 0 := by have := binary small w w;omega
    rw [h,Nat.cast_zero,zero_mul,add_zero] at dw
    have ewy : d w = d y - 1 := mul_left_cancel₀ (dim_pos x).ne' (by linarith)
    nlinarith [minimal w nw]
  refine ⟨e,ex,path_unique (t := categoryTable ℂ e) (b := fun i => e.symm (δ (e i)))
    (by simpa only [← eu,Equiv.symm_apply_apply] using categoryTable_laws ℂ e) ?_⟩
  intro i j
  change N (e 4) (e i) (e j) = _
  rw [ex]
  have fz : N x z y = 1 := by rw [swap,fy];simp [Ne.symm zx]
  have fw : N x w z = 1 := (swap _ _).trans aw
  fin_cases i <;> fin_cases j <;>
    simp [eu,ex,ey,ez,ew,unit,fx,fy,fz,fw,zz,ww,aw,swap z o,swap z x,swap w o,swap w x,swap w y,
      nx,nz,yx,zy,Ne.symm nx,Ne.symm ny,Ne.symm nz,Ne.symm nw,
      Ne.symm yx,Ne.symm zx,Ne.symm zy,Ne.symm wx,Ne.symm wy,Ne.symm wz] <;> decide

end SmallGenerator
end CatLib.RankFive
