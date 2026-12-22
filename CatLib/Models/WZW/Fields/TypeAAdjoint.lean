/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:03:35 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeAAffine
public import CatLib.Models.WZW.Fields.DimensionSupport

/-! # The adjoint subcategory and individual dimension fields in type A -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "V" => exterior hn hk 1
local notation "O" => Weight.vacuum (T) k
local notation "J" => Fin (n+1)
local notation "L" => Weight (T) k

theorem shift_exists (j : J) (a : L) :
    ∃ b : L, affineLabel hn b = fun i => affineLabel hn a (i+j) :=
  affine_exists hn _ (fun _ => affine_nonneg hn _ _)
    ((Equiv.sum_comp (Equiv.addRight j) _).trans (affine_sum hn a))

def rotate (j : J) : Equiv.Perm (L) :=
  let f (u : J) (a : L) := (shift_exists hn u a).choose
  have h (u : J) : Function.LeftInverse (f (-u)) (f u) := by
    intro a
    apply affine_inj hn
    dsimp only [f]
    rw [(shift_exists hn (-u) _).choose_spec,(shift_exists hn u a).choose_spec]
    simp
  ⟨f j,f (-j),h j,by simpa [Function.RightInverse] using h (-j)⟩

theorem rotate_apply (j : J) (a : L) (i : J) :
    affineLabel hn (rotate hn j a) i = affineLabel hn a (i+j) :=
  congrFun (shift_exists hn j a).choose_spec i

theorem rotate_mult (j : J) (a b : L) :
    mult (V) (rotate hn j a) (rotate hn j b) = mult (V) a b := by
  rw [vector_mult,vector_mult]
  congr 1
  apply propext
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u+j,?_⟩
    ext i
    obtain ⟨y,rfl⟩ := (Equiv.addRight j).surjective i
    change affineLabel hn b (y+j) = affineLabel hn a (y+j) + step (u+j) (y+j)
    simpa only [Pi.add_apply,rotate_apply,step,add_right_comm u j (1:J),add_left_inj]
      using congrFun h y
  · rintro ⟨u,h⟩
    obtain ⟨v,rfl⟩ := (Equiv.addRight j).surjective u
    refine ⟨v,?_⟩
    ext i
    simp only [Pi.add_apply,rotate_apply,h,step,Equiv.coe_addRight,add_right_comm v j (1:J),
      add_left_inj]

include hk in
theorem corner (a : L) (j : J) (h : ∀ i, i ≠ j → affineLabel hn a i = 0) : a.qdim = 1 := by
  have e : rotate hn j a = O := by
    apply Weight.degree_injective
    ext i
    rw [← affine_succ hn,rotate_apply,h _ (by simp)]
    simp [Weight.degree,Weight.vacuum]
  rw [← (generating hn hk).symmetry _ (rotate_mult hn hk j) a,e,Weight.qdim_vacuum]

theorem move (a : L) (j : J) (h : affineLabel hn a j ≠ 0) :
    ∃ b : L, affineLabel hn b = affineLabel hn a + step j := by
  refine affine_exists hn _ ?_ (by simp [sum_add_distrib,affine_sum,sum_step])
  intro i
  have := affine_nonneg hn a i
  simp only [Pi.add_apply,step]
  split_ifs <;> subst_vars <;> omega

include hn in
theorem step_inj : Function.Injective (step (n := n)) := by
  have : NeZero n := ⟨by omega⟩
  intro i j h
  have a := congrFun h i
  have : i+1 ≠ i := by simp
  simp only [step,ite_eq_right this,ite_true] at a
  split_ifs at a <;> omega

include hk in
theorem branches (a : L) (h : a.qdim ≠ 1) :
    ∃ x y, x ≠ y ∧ mult (V) a x ≠ 0 ∧ mult (V) a y ≠ 0 := by
  obtain ⟨j,_,p⟩ := exists_ne_zero_of_sum_ne_zero ((affine_sum hn a).trans_ne
    (by exact_mod_cast (by omega : k ≠ 0)))
  have notCorner := mt (corner hn hk a j) h
  push Not at notCorner
  obtain ⟨i,n,q⟩ := notCorner
  obtain ⟨x,hx⟩ := move hn a j p
  obtain ⟨y,hy⟩ := move hn a i q
  refine ⟨x,y,fun e => n (step_inj hn (add_left_cancel
    (hy.symm.trans (e ▸ hx)))),?_,?_⟩
  · rw [vector_mult,ite_eq_left ⟨_,hx⟩]; exact one_ne_zero
  · rw [vector_mult,ite_eq_left ⟨_,hy⟩]; exact one_ne_zero

theorem predecessor (a : L) (h : mult a (V) (V) ≠ 0) (p : a ≠ O) :
    (V).degree = a.degree + eps (Fin.last n) := by
  rw [mult_comm,mult_ne,vector_verlinde] at h
  split at h
  · rename_i hr
    obtain ⟨j,hj⟩ := hr
    cases j using Fin.lastCases with
    | last => exact hj
    | cast i =>
      exfalso
      have z := congrFun hj i
      simp only [Weight.degree,exterior,exteriorLabel,Pi.add_apply,eps,Fin.ext_iff,
        Fin.val_castSucc,Fin.val_succ] at z
      have hi : i.val = 0 := by split_ifs at z <;> omega
      apply p
      apply Weight.degree_injective
      ext u
      change (a.val u : ℤ) = 0
      have x := congrFun hj u
      simp only [Weight.degree,exterior,exteriorLabel,Pi.add_apply,eps,Fin.ext_iff,
        Fin.val_castSucc,Fin.val_succ,hi] at x
      split_ifs at x <;> first | contradiction | omega
  · contradiction

include hk in
theorem adjoint {a : L} (h : a.qdim ≠ 1) (S : L → Prop) (s : FusionClosed S) (m : S a) :
    ∀ b, Diagonal S b := by
  obtain ⟨_,_,l,p,q⟩ := branches hn hk a h
  obtain ⟨z,hz,u,v⟩ := common_diagonal l p q
  apply (generating hn hk).diagonal s
  intro w hw
  by_cases e : w = O
  · exact e.symm ▸ s.vacuum
  have eq : w = z := Weight.degree_injective (add_right_cancel
    ((predecessor hn hk w hw e).symm.trans (predecessor hn hk z u hz)))
  rw [eq]
  exact s.diagonal m _ v

local notation "B" => fusionBasedRingData (C := W (T) k) ℂ

include hk in
theorem label_trichotomy [Fintype (SimpleClass (W (A n hn) k))] (a : L) :
    a.labelField = ⊥ ∨ a.labelField = (B).globalFPField ∨ a.labelField = (B).simpleFPField :=
  a.label_trichotomy hk (adjoint hn hk)

end CatLib.WZW.TypeA
