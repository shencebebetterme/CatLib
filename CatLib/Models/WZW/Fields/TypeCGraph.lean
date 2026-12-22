/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:15:55 +08:00
-/
module

public import CatLib.Models.WZW.Fields.AffineLabels
public import CatLib.Models.WZW.Fields.TypeCFields

/-! # The vector fusion graph in type C is motion along the affine chain -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "V" => exterior hn hk 1
local notation "O" => Weight.vacuum (T) k
local notation "J" => Bool × Fin n
local notation "L" => Weight (T) k
local notation "Y" => exterior hn hk 2
local notation "Z" => Equiv.symm (dynkinCoordinates (T))
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "F" => Fin (n+1)

def Adjacent (i j : F) : Prop := i.val+1 = j.val ∨ j.val+1 = i.val

def delta (i j x : F) : ℤ := (if j = x then 1 else 0) - (if i = x then 1 else 0)

theorem sum_delta (i j : F) : ∑ x, delta i j x = 0 := by
  simp [delta,sum_sub_distrib]

theorem forward (a b : L) (i : Fin n) :
    b.degree = a.degree + eps i ↔
      affineLabel b = affineLabel a + delta i.castSucc i.succ := by
  have h (j : Fin n) : delta i.castSucc i.succ j.succ = eps i j := by
    simp only [delta,eps,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,Nat.succ.injEq]
  constructor
  · intro e
    refine tail_eq (by simp [sum_add_distrib,affine_sum,sum_delta]) ?_
    intro j
    simp only [Pi.add_apply,affine_succ,h,e]
  · intro e
    ext j
    simpa only [Pi.add_apply,affine_succ,h] using congrFun e j.succ

theorem backward (a b : L) (i : Fin n) :
    b.degree = a.degree + -eps i ↔
      affineLabel b = affineLabel a + delta i.succ i.castSucc := by
  have d : delta i.succ i.castSucc = -delta i.castSucc i.succ := by
    ext x
    simp [delta]
  rw [d,eq_add_neg_iff_add_eq,eq_add_neg_iff_add_eq,eq_comm,forward,eq_comm]

def Edge (a b : L) := ∃ i j : F, Adjacent i j ∧ affineLabel b = affineLabel a + delta i j

theorem vector_mult (a b : L) : mult (V) a b = if Edge hn a b then 1 else 0 := by
  have eq : (∃ u : J, b.degree = a.degree + step u) ↔ Edge hn a b := by
    constructor
    · rintro ⟨⟨_|_,i⟩,e⟩
      · exact ⟨i.succ,i.castSucc,Or.inr rfl,(backward hn a b i).mp e⟩
      exact ⟨i.castSucc,i.succ,Or.inl rfl,(forward hn a b i).mp e⟩
    rintro ⟨i,j,h,e⟩
    rcases h with u|u
    · let x : Fin n := ⟨i.val,by omega⟩
      exact ⟨(true,x),(forward hn a b x).mpr (by
        rw [show x.castSucc = i from Fin.ext rfl,show x.succ = j from Fin.ext u]; exact e)⟩
    let x : Fin n := ⟨j.val,by omega⟩
    exact ⟨(false,x),(backward hn a b x).mpr (by
      rw [show x.castSucc = j from Fin.ext rfl,show x.succ = i from Fin.ext u]; exact e)⟩
  apply Nat.cast_injective (R := ℂ)
  simp only [mult_cast,vector_verlinde,eq,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero,Nat.cast_one]

theorem generating : Generating (V) := by
  intro P h hs
  refine column_induction (fun _ => rfl) h ?_
  intro a b j hj
  apply hs
  rw [mult_ne,vector_verlinde,ite_eq_left ⟨(true,j),hj⟩]
  exact one_ne_zero

theorem flip_exists (a : L) : ∃ b : L, affineLabel b = fun i => affineLabel a i.rev :=
  affine_exists (fun _ => rfl) _ (fun _ => affine_nonneg _ _)
    ((Equiv.sum_comp Fin.revPerm _).trans (affine_sum a))

def flipChain : Equiv.Perm (L) :=
  let f (a : L) := (flip_exists hn a).choose
  have h : Function.Involutive f := by
    intro a
    apply affine_inj
    unfold f
    rw [(flip_exists hn _).choose_spec,(flip_exists hn a).choose_spec]
    simp
  ⟨f,f,h,h⟩

theorem flip_apply (a : L) (i : F) :
    affineLabel (flipChain hn a) i = affineLabel a i.rev :=
  congrFun (flip_exists hn a).choose_spec i

theorem flip_edge (a b : L) (h : Edge hn a b) : Edge hn (flipChain hn a) (flipChain hn b) := by
  obtain ⟨i,j,p,e⟩ := h
  refine ⟨i.rev,j.rev,?_,?_⟩
  · unfold Adjacent at *
    simp only [Fin.val_rev]
    omega
  ext x
  simp only [flip_apply,e,Pi.add_apply,delta,Fin.rev_eq_iff]

theorem flip_mult (a b : L) :
    mult (V) (flipChain hn a) (flipChain hn b) = mult (V) a b := by
  rw [vector_mult,vector_mult]
  have e : Edge hn (flipChain hn a) (flipChain hn b) ↔ Edge hn a b := by
    refine ⟨fun h => ?_,flip_edge hn _ _⟩
    exact (flipChain hn).symm_apply_apply a ▸ (flipChain hn).symm_apply_apply b ▸
      flip_edge hn _ _ h
  simp only [e]

end CatLib.WZW.TypeC
