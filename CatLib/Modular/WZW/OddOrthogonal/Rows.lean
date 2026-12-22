/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:26:52 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Graph
public import CatLib.Modular.WZW.TypeBPosition

/-! # Orthogonal diagrams and type B tensor weights -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType OrthogonalDiagram YoungDiagram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "L" => Weight (T) (K)
local notation "U" => spinNode hn
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)

abbrev TensorWeight := {a : L // Even (a.val (U))}

def Rows (a : L) (b : Label n) : Prop :=
  ∀ j : Fin n, doubled j a.degree = 2*(b.val.rowLen j.val : ℤ)

theorem dynkin_rows (b : Label n) : ∃ a : TensorWeight hn, Rows hn a.val b := by
  let f (i : Fin n) := if i.val+1 < n then b.val.rowLen i.val - b.val.rowLen (i.val+1)
    else 2*b.val.rowLen i.val
  let z (i : Fin n) := (f i : ℤ)
  have hu := spinNode_last hn
  have e : f (U) = 2*b.val.rowLen (U).val := ite_eq_right (by omega)
  have d (j : Fin n) : doubled j z = 2*(b.val.rowLen j.val : ℤ) := by
    refine doubled_ext hn z (fun i => 2*(b.val.rowLen i.val : ℤ)) ?_ ?_ j
    · intro i l h
      have := b.val.rowLen_anti i.val l.val (by omega)
      simp only [z,f,ite_eq_left l.isLt,h]
      omega
    simp only [z,e,Nat.cast_mul,Nat.cast_ofNat]
  have h := doubled_first hn z (i₀) (i₁) rfl rfl
  rw [d,d,show (T).signedLevel z = _ from (T).signedLevel_cast f] at h
  have w : (T).level f ≤ K := by
    have := b.property.rows
    dsimp at h
    omega
  exact ⟨⟨⟨f,w⟩,by change Even (f (U)); rw [e]; exact even_two_mul _⟩,d⟩

private theorem decreasing {f : Fin n → ℕ}
    (h : ∀ i j : Fin n, i.val+1=j.val → f j ≤ f i) : Antitone f := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n => exact Fin.antitone_iff_succ_le.mpr (fun i => h _ _ rfl)

theorem exists_rows (a : TensorWeight hn) : ∃ b : Label n, Rows hn a.val b := by
  let w := a.val.degree
  let f (i : Fin n) := (doubled i w).toNat / 2
  have hu := spinNode_last hn
  have d (j : Fin n) : doubled j w = 2*(f j : ℤ) := by
    suffices ∀ m : ℕ, ∀ i : Fin n, n ≤ i.val + m → doubled i w = 2*(f i : ℤ) from
      this n j (by omega)
    intro m
    induction m with
    | zero => intro i h; omega
    | succ m ih =>
      intro i h
      by_cases eq : i = (U)
      · subst i
        obtain ⟨v,hv⟩ := a.property
        unfold f
        rw [doubled_last]
        change (a.val.val (U) : ℤ) = 2*((((a.val.val (U) : ℤ).toNat / 2 : ℕ) : ℤ))
        omega
      let l : Fin n := ⟨i.val+1,by omega⟩
      have hl : i.val+1 = l.val := rfl
      have := ih l (by omega)
      have g := doubled_step w i l hl
      have e : 0 ≤ w i := Int.natCast_nonneg _
      unfold f
      omega
  have ant : Antitone f := by
    apply decreasing
    intro i j h
    have e := doubled_step w i j h
    have := d i
    have := d j
    have : 0 ≤ w i := Int.natCast_nonneg _
    omega
  have bound : f (i₀) + f (i₁) ≤ 2*n+1 := by
    have h := doubled_first hn w (i₀) (i₁) rfl rfl
    rw [d,d,show (T).signedLevel w = _ from (T).signedLevel_cast a.val.val] at h
    have := a.val.property
    omega
  let s := (Finset.range n ×ˢ Finset.range (2*n+1)).filter
    (fun x => ∃ h : x.1 < n, x.2 < f ⟨x.1,h⟩)
  have test (i j : ℕ) : (i,j) ∈ s ↔ ∃ h : i < n, j < f ⟨i,h⟩ := by
    simp only [s,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    refine and_iff_right_of_imp ?_
    rintro ⟨h,u⟩
    have := ant (show (i₀) ≤ (⟨i,h⟩ : Fin n) from Nat.zero_le _)
    exact ⟨h,by omega⟩
  let b : YoungDiagram := ⟨s,by
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨h,u⟩ p
    change k ≤ i at h
    change l ≤ j at u
    obtain ⟨hi,t⟩ := (test i j).mp p
    exact (test k l).mpr ⟨by omega,(u.trans_lt t).trans_le (ant (show (⟨k,by omega⟩ : Fin n) ≤ ⟨i,hi⟩ from h))⟩⟩
  have row (i : Fin n) : b.rowLen i.val = f i := by
    apply row_eq
    intro j
    exact (test _ _).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨i.isLt,h⟩⟩
  have col : b.colLen 0 ≤ n := by
    by_contra! v
    obtain ⟨h,_⟩ := (test n 0).mp (mem_iff_lt_colLen.mpr v)
    omega
  have hb : Short n b := by
    rw [← row,← row] at bound
    have := b.colLen_anti 0 1 (by decide)
    exact ⟨⟨bound,by omega⟩,col⟩
  refine ⟨⟨b,hb⟩,fun j => ?_⟩
  exact (d j).trans (by rw [row])

theorem rows_unique {a : L} {b c : Label n} (h : Rows hn a b) (v : Rows hn a c) :
    b = c := by
  apply Subtype.ext
  apply SetLike.ext
  rintro ⟨i,j⟩
  by_cases e : i < n
  · have p := h ⟨i,e⟩
    have q := v ⟨i,e⟩
    dsimp only at p q
    rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen]
    omega
  rw [mem_iff_lt_colLen,mem_iff_lt_colLen]
  have := b.property.bound
  have := c.property.bound
  have := b.val.colLen_anti 0 j (by omega)
  have := c.val.colLen_anti 0 j (by omega)
  omega

theorem weight_unique {a b : L} {c : Label n} (h : Rows hn a c) (v : Rows hn b c) :
    a = b := by
  apply Weight.degree_injective
  ext (i : Fin n)
  have p (j : Fin n) := (h j).trans (v j).symm
  by_cases e : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,e⟩
    have f := doubled_step a.degree i j rfl
    rw [p,p,doubled_step b.degree i j rfl] at f
    omega
  have := spinNode_last hn
  have f := p (U)
  rw [doubled_last,doubled_last] at f
  rwa [show i = (U) by omega]

def diagrams : TensorWeight hn ≃ Label n where
  toFun a := (exists_rows hn a).choose
  invFun b := (dynkin_rows hn b).choose
  left_inv a := Subtype.ext (weight_unique hn (dynkin_rows hn _).choose_spec (exists_rows hn a).choose_spec)
  right_inv b := rows_unique hn (exists_rows hn _).choose_spec (dynkin_rows hn b).choose_spec

theorem diagram_rows (a : TensorWeight hn) : Rows hn a.val (diagrams hn a) :=
  (exists_rows hn a).choose_spec

end CatLib.WZW.TypeB
