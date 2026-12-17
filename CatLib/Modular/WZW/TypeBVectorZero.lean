/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:51:53 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBVectorSupport
public import CatLib.Modular.WZW.ExtremalLine
public import CatLib.Modular.WZW.MinusculeSummand

/-! # The zero weight line of the type B vector representation

Only the final simple root raises zero to a weight of the module.
This raising map is injective on the zero weight space by simplicity.
Conversely, the rank-one string at the final root produces a nonzero
vector of weight zero since its quantum integer of order two is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType QuantumGroup QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "D" => DynkinType.quantumDatum (T) k
local notation "J" => Bool × Fin n
local notation "A" => vector hn hk
local notation "X" => Weight.alcoveModule (A)
local notation "U" => spinNode hn
local notation "E" => FiniteModuleRep.ρ (WeightModule.obj (X)) (dp (D) Half.pos (U) 1)

theorem vector_step_index (j : J) :
    ∃! i : (X).Index, (X).p.degree i = step j := by
  obtain ⟨w,h⟩ := vector_mem hn hk j
  change (T).onLattice w (A).vector = _ at h
  have e := (A).extremal_index w
  rwa [h,Equiv.apply_symm_apply] at e

theorem short_degree : eps (U) = (T).cartan (U) :=
  eps_last hn _ (by simp [spinNode]; omega)

private theorem step_bound (j : J) (i : Fin n) :
    step j i ≤ if i.val+1 = n then 2 else 1 := by
  rcases j with ⟨_ | _,l⟩ <;> simp only [step,eps,Pi.neg_apply,Bool.false_eq_true,
    ite_false,ite_true] <;> split_ifs <;> omega

theorem vector_bound {a : Fin n → ℤ} {x : (X).obj.V} (hx : (X).p.proj a x = x)
    (hne : x ≠ 0) (i : Fin n) : a i ≤ if i.val+1 = n then 2 else 1 := by
  obtain ⟨j,hj⟩ := degree_of_proj (A).integrableModule hx hne
  change (X).p.degree j = a at hj
  rcases vector_support hn hk j with h|⟨l,h⟩
  · rw [← hj,h,Pi.zero_apply]; split <;> omega
  rw [← hj,h]
  exact step_bound l i

private theorem short_proj {x : (X).obj.V} (hx : (X).p.proj 0 x = x) :
    (X).p.proj (eps (U)) ((E) x) = (E) x := by
  have h := ((A).alcoveModule_integral 0 x hx).shift .pos (U) 1
  have e : 0 + displacement (D) .pos (U) 1 = eps (U) := by
    rw [zero_add,short_degree hn]
    ext i
    change (↑(1 : ℕ) : ℤ) * (T).cartan (U) i = _
    rw [Nat.cast_one,one_mul]
  exact e ▸ h.proj

theorem short_injective {x : (X).obj.V} (hx : (X).p.proj 0 x = x) (he : (E) x = 0) :
    x = 0 := by
  by_contra hn'
  have g : (0 : Fin n → ℤ) = (A).degree := by
    refine (A).degree_of_killed hx hn' ?_
    intro i m hm
    by_contra h
    have e := vector_bound hn hk (((A).alcoveModule_integral 0 x hx).shift .pos i m).proj h i
    simp only [Pi.add_apply,Pi.zero_apply,zero_add,displacement,(D).diag] at e
    split at e
    · rename_i hi
      have ei : i = (U) := Fin.ext (by simp [spinNode]; omega)
      have em : m = 1 := by omega
      exact h (ei.symm ▸ em.symm ▸ he)
    omega
  let i : Fin n := ⟨0,by omega⟩
  exact step_ne_zero (true,i) (g.trans (vector_degree hn hk i rfl)).symm

theorem vector_zero_index : ∃! i : (X).Index, (X).p.degree i = 0 := by
  obtain ⟨i,hi,_⟩ := vector_step_index hn hk (true,U)
  change (X).p.degree i = eps (U) at hi
  let x := (X).p.basis i
  have hx : (X).p.proj (eps (U)) x = x := by
    unfold x
    rw [WeightBasis.proj_basis,ite_eq_left hi]
  have e : eps (U) (U) = (↑(2 : ℕ) : ℤ) := by
    rw [short_degree hn]
    exact (D).diag (U)
  have h : (X).HighestAt (U) (eps (U)) x := by
    refine ⟨(A).alcoveModule_integral _ _ hx,fun m hm => ?_⟩
    by_contra h'
    have g := vector_bound hn hk (((A).alcoveModule_integral _ _ hx).shift .pos (U) m).proj h' (U)
    simp only [Pi.add_apply,e,displacement,(D).diag] at g
    split at g <;> omega
  let y := (X).obj.ρ (dp (D) .neg (U) 1) x
  have hy : (X).p.proj 0 y = y := by
    have g : eps (U) + displacement (D) .neg (U) 1 = 0 := by
      rw [short_degree hn]
      ext j
      change (T).cartan (U) j + (↑(1 : ℕ) : ℤ) * (-(T).cartan (U) j) = 0
      simp
    exact g ▸ (h.shift .neg (U) 1).proj
  have ne : quantumInteger ℂ ((D).param (U)) 2 ≠ 0 := by
    intro hne
    have hl := Nat.le_of_dvd (show 0 < 2 by decide)
      (((T).quantumInteger_eq_zero_iff k (U) 2).mp hne)
    have hp := (T).corootScale_pos (U)
    unfold corootScale at hp
    have := Nat.le_mul_of_pos_left (k+(T).dualCoxeter) hp
    have := (T).one_lt_dualCoxeter
    omega
  have ny : y ≠ 0 := by
    have g := h.raise e (r := 1) (t := 1) (by decide) le_rfl
    rw [choose_one, Nat.sub_self,dp_zero,map_one,Module.End.one_apply] at g
    change (E) y = quantumInteger ℂ ((D).param (U)) 2 • x at g
    intro hz
    rw [hz,map_zero] at g
    exact smul_ne_zero ne ((X).p.basis.ne_zero i) g.symm
  obtain ⟨j,hj⟩ := degree_of_proj (A).integrableModule hy ny
  change (X).p.degree j = 0 at hj
  refine ⟨j,hj,fun l hl => ?_⟩
  have h0 (u : (X).Index) (hu : (X).p.degree u = 0) :
      (X).p.proj 0 ((X).p.basis u) = (X).p.basis u := by
    rw [WeightBasis.proj_basis,ite_eq_left hu]
  have hne : (E) ((X).p.basis j) ≠ 0 := fun h' =>
    (X).p.basis.ne_zero j (short_injective hn hk (h0 j hj) h')
  obtain ⟨z,hz⟩ := (A).homogeneous_line (vector_step_index hn hk (true,U))
    (short_proj hn hk (h0 l hl)) (short_proj hn hk (h0 j hj)) hne
  have eq : (X).p.basis l = z • (X).p.basis j := by
    apply sub_eq_zero.mp
    apply short_injective hn hk
    · rw [map_sub,map_smul,h0 j hj,h0 l hl]
    rw [map_sub,map_smul,hz,sub_self]
  by_contra hlj
  have q := congrArg (fun v => (X).p.basis.repr v l) eq
  simp [hlj] at q

end CatLib.WZW.TypeB
