/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Regular
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # The exchange condition for the regular matchings

Left and right multiplication commute. If a right step changes a left
descent then their edges coincide. Induction gives the exchange condition
on a word of any length. This lets us recognize the type A₃ matching
without assuming a presentation of the generated fusion subcategory.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Exchange
open Actions
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

/-- Left and right matched neighbors and reversal. -/
structure System (ι : Type*) where
  root : ι
  H : ι → ℕ
  L : Color → ι → ι
  R : Color → ι → ι
  rev : ι → ι
  base : H root = 0
  root_rev : rev root = root
  root_eq : ∀ c, R c root = L c root
  distinct : Function.Injective (fun c => L c root)
  inverse : ∀ c, Function.Involutive (L c)
  step : ∀ c i, H (L c i) = H i + 1 ∨ H i = H (L c i) + 1
  swap : ∀ c i, rev (L c i) = R c (rev i)
  height_rev : ∀ i, H (rev i) = H i
  commute : ∀ c b i, L c (R b i) = R b (L c i)
  change : ∀ c b i, H i < H (L c i) → H (L c (R b i)) < H (R b i) → L c i = R b i
  adjacent₁ : L s₁ (L s₂ root) ≠ L s₂ (L s₁ root)
  adjacent₂ : L s₂ (L s₃ root) ≠ L s₃ (L s₂ root)

/-- The words obtained by deleting a single letter. -/
def deletions : List Color → List (List Color)
  | [] => []
  | a :: w => w :: (deletions w).map (a :: ·)

theorem size {v w : List Color} (h : v ∈ deletions w) : v.length + 1 = w.length := by
  induction w generalizing v with
  | nil => simp [deletions] at h
  | cons a w ih =>
    simp only [deletions,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨t,p,rfl⟩
    · rfl
    simp [ih p]

private theorem last (w : List Color) (b : Color) : w ∈ deletions (w ++ [b]) := by
  induction w with
  | nil => simp [deletions]
  | cons a w ih =>
    rw [List.cons_append,deletions]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,ih,rfl⟩)

private theorem extend {v w : List Color} (h : v ∈ deletions w) (b : Color) :
    v ++ [b] ∈ deletions (w ++ [b]) := by
  induction w generalizing v with
  | nil => simp [deletions] at h
  | cons a w ih =>
    simp only [deletions,List.mem_cons,List.mem_map] at h
    rw [List.cons_append,deletions]
    rcases h with rfl|⟨t,p,rfl⟩
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t ++ [b],ih p,rfl⟩)

namespace System
variable {ι : Type*} (S : System ι)

def eval : List Color → ι
  | [] => S.root
  | a :: w => S.L a (eval w)

theorem app (w : List Color) (b : Color) :
    S.eval (w ++ [b]) = S.R b (S.eval w) := by
  induction w with
  | nil => exact (S.root_eq b).symm
  | cons a w ih => rw [List.cons_append,eval,ih,eval,S.commute]

theorem reverse (w : List Color) : S.eval w.reverse = S.rev (S.eval w) := by
  induction w with
  | nil => exact S.root_rev.symm
  | cons a w ih => rw [List.reverse_cons,S.app,ih,eval,S.swap]

theorem le (w : List Color) : S.H (S.eval w) ≤ w.length := by
  induction w with
  | nil => exact S.base.le
  | cons a w ih =>
    rw [eval,List.length_cons]
    have q := S.step a (S.eval w)
    omega

/-- Every left descent of an evaluated word deletes one of its letters. -/
theorem exchange (a : Color) (w : List Color) (desc : S.H (S.L a (S.eval w)) < S.H (S.eval w)) :
    ∃ v ∈ deletions w, S.L a (S.eval w) = S.eval v := by
  induction w using List.reverseRecOn with
  | nil => simp [eval,S.base] at desc
  | append_singleton w b ih =>
    rw [S.app] at desc ⊢
    rcases S.step a (S.eval w) with asc|d
    · have e := S.change a b (S.eval w) (by omega) desc
      exact ⟨w,last w b,by rw [← e,S.inverse a _]⟩
    obtain ⟨v,hv,p⟩ := ih (by omega)
    exact ⟨v ++ [b],extend hv b,by rw [S.commute,p,S.app]⟩
end System

/-- Left multiplication on the model, dual to the catalog's right action. -/
def left : Color → Fin 24 → Fin 24 :=
  ![![1,0,4,5,2,3,9,10,11,6,7,8,15,16,17,12,13,14,20,21,18,19,23,22],
    ![2,6,0,7,9,12,1,3,13,4,15,18,5,8,19,10,20,22,11,14,16,23,17,21],
    ![3,5,8,0,11,1,14,13,2,17,16,4,19,7,6,21,10,9,22,12,23,15,18,20]]

def idx : List Color → Fin 24
  | [] => 0
  | a :: w => left a (idx w)

local notation "ht" => rank24.height

theorem idx_word : ∀ i, idx (word i) = i := by decide +kernel

theorem length_word : ∀ i, (word i).length = ht i := by decide +kernel

theorem delta : ∀ c i, ht (left c i) = ht i + 1 ∨ ht i = ht (left c i) + 1 := by
  decide +kernel

theorem cancel : ∀ c i, left c (left c i) = i := by decide +kernel

theorem idx_le (w : List Color) : ht (idx w) ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons c w ih =>
    rw [idx,List.length_cons]
    have q := delta c (idx w)
    omega

theorem right (w : List Color) (b : Color) :
    idx (w ++ [b]) = rank24.mate b (idx w) := by
  have q : ∀ a c i, left a (rank24.mate c i) = rank24.mate c (left a i) := by decide +kernel
  induction w with
  | nil => exact (show ∀ d, idx [d] = rank24.mate d 0 by decide +kernel) b
  | cons a w ih => rw [List.cons_append,idx,ih,idx,q]

def test (x y : List Color) : Bool :=
  (deletions y).any fun v => idx x.tail == idx v

def compareWords (x y : List Color) : Bool :=
  test x y && test y x && test x.reverse y.reverse && test y.reverse x.reverse

def exceptional (x y : List Color) : Bool :=
  (x == [s₁,s₂] && y == [s₂,s₁]) || (x == [s₂,s₁] && y == [s₁,s₂]) ||
  (x == [s₂,s₃] && y == [s₃,s₂]) || (x == [s₃,s₂] && y == [s₂,s₃])

set_option maxHeartbeats 3800000 in
/-- A two-sided deletion comparison distinguishes a growing extension
from every other model word at the same height, with just the two
adjacent pairs at length two left to distinguish. -/
theorem separate : ∀ a i j, 1 ≤ ht i → ht j = ht i + 1 → ht (left a i) = ht j →
    compareWords (a :: word i) (word j) → left a i = j ∨ exceptional (a :: word i) (word j) := by
  decide +kernel

namespace System
variable {ι : Type*} (S : System ι)

def Correct (n : ℕ) : Prop :=
  (∀ i, ht i ≤ n → S.H (S.eval (word i)) = ht i) ∧
  (∀ i j, ht i ≤ n → ht j ≤ n → S.eval (word i) = S.eval (word j) → i = j) ∧
  (∀ w : List Color, w.length ≤ n → S.eval w = S.eval (word (idx w)))

variable {n : ℕ} (ih : S.Correct n)
include ih

private theorem equal_idx {v w : List Color} (a : v.length ≤ n) (b : w.length ≤ n)
    (eq : S.eval v = S.eval w) : idx v = idx w :=
  ih.2.1 _ _ ((idx_le _).trans a) ((idx_le _).trans b)
    ((ih.2.2 v a).symm.trans (eq.trans (ih.2.2 w b)))

private theorem grows {w : List Color} (len : w.length = n+1)
    (level : ht (idx w) = n+1) : S.H (S.eval w) = n+1 := by
  cases w with
  | nil => simp at len
  | cons c v =>
    rw [List.length_cons,Nat.succ.injEq] at len
    rw [idx] at level
    have bound := idx_le v
    have adj := delta c (idx v)
    have d : S.H (S.eval v) = n := by
      rw [ih.2.2 v len.le, ih.1 _ (bound.trans_eq len)]
      omega
    rw [eval]
    rcases S.step c (S.eval v) with f|f
    · omega
    obtain ⟨z,hz,q⟩ := S.exchange c v (by omega)
    have sz := size hz
    have equ : S.eval v = S.eval (c :: z) := by rw [eval,← q,S.inverse c _]
    have e := S.equal_idx ih len.le (by rw [List.length_cons];omega) equ
    have lim := idx_le z
    rw [idx] at e
    rw [e,cancel] at level
    omega

private theorem test_pass {v w : List Color} (a : v.length = n+1) (b : w.length = n+1)
    (eq : S.eval v = S.eval w) (av : S.H (S.eval v) = n+1) : test v w := by
  cases v with
  | nil => simp at a
  | cons c v =>
    have small := S.le v
    rw [List.length_cons] at a
    have factor : S.L c (S.eval w) = S.eval v := by rw [← eq,eval,S.inverse c _]
    obtain ⟨t,ht',z⟩ := S.exchange c w (by rw [factor,← eq,av]; omega)
    have len := size ht'
    rw [factor] at z
    exact List.any_eq_true.mpr ⟨t, ht', beq_iff_eq.mpr
      (S.equal_idx ih (v := v) (by omega) (by omega) z)⟩

private theorem distinguish {c : Color} {i j : Fin 24}
    (li : ht i = n) (lj : ht j = n+1) (step : ht (left c i) = n+1)
    (eq : S.eval (c :: word i) = S.eval (word j)) : left c i = j := by
  by_cases z : n = 0
  · have hi : i = 0 := (show ∀ t, ht t = 0 → t = 0 by decide) i (li.trans z)
    have hj : ht j = 1 := by omega
    obtain ⟨b,hb,hn⟩ := (show ∀ t, ht t = 1 → ∃ b, word t = [b] ∧ left b 0 = t by decide) j hj
    rw [hi,hb] at eq
    have cb : c = b := S.distinct eq
    rw [hi,cb,hn]
  have a : (c :: word i).length = n+1 := by rw [List.length_cons,length_word,li]
  have b := (length_word j).trans lj
  have av := S.grows ih a (by rw [idx,idx_word];exact step)
  have aw := S.grows ih b (by rw [idx_word];exact lj)
  have eq' : S.eval (c :: word i).reverse = S.eval (word j).reverse := by
    rw [S.reverse,S.reverse,eq]
  have comp : compareWords (c :: word i) (word j) := by
    simp only [compareWords,Bool.and_eq_true]
    exact ⟨⟨⟨S.test_pass ih a b eq av,S.test_pass ih b a eq.symm aw⟩,
      S.test_pass ih (List.length_reverse.trans a) (List.length_reverse.trans b)
        eq' (by rw [S.reverse,S.height_rev,av])⟩,
      S.test_pass ih (List.length_reverse.trans b) (List.length_reverse.trans a)
        eq'.symm (by rw [S.reverse,S.height_rev,aw])⟩
  refine (separate c i j (by omega) (by omega) (step.trans lj.symm) comp).resolve_right ?_
  intro h
  simp only [exceptional,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ((⟨l,r⟩|⟨l,r⟩)|⟨l,r⟩)|⟨l,r⟩ <;> rw [l,r] at eq
  · exact S.adjacent₁ eq
  · exact S.adjacent₁ eq.symm
  · exact S.adjacent₂ eq
  · exact S.adjacent₂ eq.symm

variable (e : Fin 24 ≃ ι) (height : ∀ i, S.H (e i) = ht i)

include height in
private theorem next : S.Correct (n+1) := by
  have level (i) (hi : ht i ≤ n+1) : S.H (S.eval (word i)) = ht i := by
    by_cases l : ht i ≤ n
    · exact ih.1 i l
    have d : ht i = n+1 := by omega
    exact (S.grows ih ((length_word i).trans d) (by rw [idx_word,d])).trans d.symm
  have inj (i j) (hi : ht i ≤ n+1) (hj : ht j ≤ n+1)
      (eq : S.eval (word i) = S.eval (word j)) : i = j := by
    have len : ht i = ht j :=
      (level i hi).symm.trans ((congrArg S.H eq).trans (level j hj))
    by_cases l : ht i ≤ n
    · exact ih.2.1 i j l (len ▸ l) eq
    have pos : 0 < ht i := by omega
    obtain ⟨c,k,p,q⟩ := (show ∀ i, 0 < ht i → ∃ c k, word i = c :: word k ∧ left c k = i
      by decide +kernel) i pos
    have size' := length_word i
    rw [p,List.length_cons,length_word] at size'
    rw [p] at eq
    exact q.symm.trans (S.distinguish ih (by omega) (by omega) (by rw [q];omega) eq)
  let T := {i // ht i ≤ n+1}
  let f : T → T := fun i => ⟨e.symm (S.eval (word i.val)), by
    rw [← height,e.apply_symm_apply,level _ i.property]
    exact i.property⟩
  have fi : Function.Injective f := by
    intro i j eq
    exact Subtype.ext (inj _ _ i.property j.property
      (e.symm.injective (congrArg Subtype.val eq)))
  have full (x : ι) (h : S.H x ≤ n+1) : ∃ i, ht i ≤ n+1 ∧ S.eval (word i) = x := by
    have p : ht (e.symm x) ≤ n+1 := by rw [← height,e.apply_symm_apply]; exact h
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective fi ⟨e.symm x,p⟩
    exact ⟨i.val, i.property, e.symm.injective (congrArg Subtype.val hi)⟩
  refine ⟨level,inj,?_⟩
  intro w hw
  cases w with
  | nil => rfl
  | cons c y =>
    rw [List.length_cons] at hw
    let i := idx y
    have hi : ht i ≤ n := (idx_le y).trans (by omega)
    rw [eval, ih.2.2 y (by omega), idx]
    change S.eval (c :: word i) = S.eval (word (left c i))
    by_cases old : ht i < n
    · have a := ih.2.2 (c :: word i) (by rw [List.length_cons,length_word]; omega)
      rwa [idx,idx_word] at a
    rcases delta c i with asc|desc
    · have h : S.H (S.eval (c :: word i)) = n+1 := S.grows ih
        (by rw [List.length_cons,length_word];omega) (by rw [idx,idx_word];omega)
      obtain ⟨j,hj,b⟩ := full _ h.le
      have tj : ht j = n+1 := by rw [← level _ hj,b,h]
      rw [S.distinguish ih (by omega : ht i = n) tj (by omega : ht (left c i) = n+1) b.symm]
      exact b.symm
    have a := ih.2.2 (c :: word (left c i)) (by rw [List.length_cons,length_word];omega)
    rw [idx,idx_word,cancel,eval] at a
    rw [eval,← a,S.inverse c _]

omit ih in
include height in
theorem correct (k : ℕ) : S.Correct k := by
  induction k with
  | zero =>
    have z : ∀ i, ht i ≤ 0 → i = 0 := by decide
    refine ⟨fun i hi => ?_,fun i j a b _ => (z i a).trans (z j b).symm,fun w h => ?_⟩
    · rw [z i hi]
      exact S.base
    · cases w with
      | nil => rfl
      | cons => simp at h
  | succ k ih => exact S.next ih e height

omit ih in
include height in
theorem identify :
    ∃ g : Fin 24 ≃ ι, g 0 = S.root ∧
      (∀ c, g (generator c) = S.L c S.root) ∧
      (∀ i, S.H (g i) = ht i) ∧
      (∀ c i, S.R c (g i) = g (rank24.mate c i)) := by
  have h := S.correct e height 7
  have small : ∀ i, ht i ≤ 6 := by decide
  have sz (i) : ht i ≤ 7 := (small i).trans (by decide)
  let f := fun i => S.eval (word i)
  have fi : Function.Injective f := fun i j => h.2.1 i j (sz i) (sz j)
  have bj : Function.Bijective f := by
    let := Fintype.ofEquiv (Fin 24) e
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,Fintype.card_congr e⟩
  refine ⟨Equiv.ofBijective f bj,rfl,fun c => ?_,fun i => h.1 i (sz i),fun c i => ?_⟩
  · change S.eval (word (generator c)) = _
    rw [show word (generator c) = [c] from (show ∀ a, word (generator a) = [a] by decide) c]
    rfl
  change S.R c (S.eval (word i)) = S.eval (word (rank24.mate c i))
  have w := h.2.2 (word i ++ [c]) (by simp only [List.length_append,length_word,List.length_singleton]; exact Nat.add_le_add_right (small i) _)
  rwa [S.app,right,idx_word] at w

end System

end CatLib.MoritaClassification.Exchange
