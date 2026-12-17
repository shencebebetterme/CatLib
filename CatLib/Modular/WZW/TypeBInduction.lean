/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:51:12 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBLetter
public import CatLib.Modular.WZW.AdditiveGenerators

/-! # Generation by the vector and spin labels of type B

A column of size n adds two spin labels. Every allowed dominant label
can be assembled from columns of size at most n and, if the spin
coefficient is odd, one initial spin label.
-/

@[expose] public section
namespace CatLib.WZW.TypeB
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "L" => Weight (T) k
local notation "J" => Bool × Fin n

theorem spin_level : (T).level (spin hn hk).val = 1 := by
  simp [spin,level,Pi.single_apply,spin_comark]

theorem vector_level : (T).level (vector hn hk).val = 1 := by
  simp [vector,level,Pi.single_apply,comark]

variable {P : Weight (B n hn) k → Prop}
  (add : ∀ (a b : Weight (B n hn) k) (j : Bool × Fin n),
    b.degree = a.degree + step j → P a → P b)
include add

private theorem add_column (a : L) (h : (T).level a.val + 2 ≤ k) (ha : P a)
    (m : ℕ) (hm : m ≤ n) (b : L) (e : b.val = a.val + exteriorLabel m) : P b := by
  induction m generalizing b with
  | zero =>
    have he : b = a := by
      apply Subtype.ext
      rw [e]
      funext i
      simp [exteriorLabel]
    exact he.symm ▸ ha
  | succ m ih =>
    let c : L := ⟨a.val + exteriorLabel m,by
      rw [level_add]
      exact (Nat.add_le_add_left (exterior_level hn m) _).trans h⟩
    refine add c b (true,⟨m,by omega⟩) ?_ (ih (by omega) c rfl)
    ext i
    change Fin n at i
    change (b.val i : ℤ) = ((a.val i + exteriorLabel m i : ℕ) : ℤ) + eps (⟨m,by omega⟩ : Fin n) i
    rw [e, Pi.add_apply]
    simp only [exteriorLabel, eps, Fin.ext_iff]
    grind

private theorem add_short (a b : L) (i : Fin n) (hi : i.val+1 < n)
    (e : b.val = Pi.single i 1 + a.val) (ha : P a) : P b := by
  by_cases hi0 : i.val = 0
  · refine add a b (true,i) ?_ ha
    ext j
    change (b.val j : ℤ) = (a.val j : ℤ) + eps i j
    rw [e,Pi.add_apply]
    simp only [Pi.single_apply,eps,Fin.ext_iff]
    split_ifs <;> omega
  have h := b.property
  rw [e,level_add,level_single, show (T).comark i = 2 by simp [comark,hi0]; omega] at h
  refine add_column hn add a (by omega) ha (i.val+1) (by omega) b ?_
  have eq : (Pi.single i 1 : Fin n → ℕ) = exteriorLabel (i.val+1) := by
    funext j
    simp only [Pi.single_apply, exteriorLabel, Fin.ext_iff]
    split_ifs <;> omega
  rw [e,add_comm]
  exact congrArg (a.val + ·) eq

private theorem add_pair (a b : L)
    (e : b.val = (spin hn hk).val + a.val + (spin hn hk).val) (ha : P a) : P b := by
  have h := b.property
  rw [e,level_add,level_add,spin_level] at h
  refine add_column hn add a (by omega) ha n le_rfl b ?_
  rw [e]
  funext i
  change Fin n at i
  simp only [spin,Pi.add_apply,Pi.single_apply,spinNode,Fin.ext_iff,exteriorLabel,rank]
  split_ifs <;> omega

/-- Every label can be reached by positive vector steps from the vacuum or spin. -/
theorem vector_induction (unit : P (Weight.vacuum _ _)) (sp : P (spin hn hk))
    (a : L) : P a := by
  let Q (x : L) := P x ∧ ∀ (y : L), y.val = x.val + (spin hn hk).val → P y
  suffices Q a from this.1
  refine (Weight.fundamental_generates (T) k).induction (P := Q) ?_ ?_ a
  · refine ⟨unit,fun y e => ?_⟩
    have he : y = spin hn hk := Subtype.ext (e.trans (zero_add _))
    exact he.symm ▸ sp
  rintro ⟨i,hi⟩ x y e ⟨hx,ih⟩
  change Fin n at i
  change Pi.single i 1 + x.val = y.val at e
  by_cases h : i.val+1 < n
  · refine ⟨add_short hn add x y i h e.symm hx, fun z d => ?_⟩
    rw [← e,add_assoc] at d
    have l := z.property
    rw [d,level_add] at l
    let w : L := ⟨x.val + (spin hn hk).val,(Nat.le_add_left _ _).trans l⟩
    exact add_short hn add w z i h d (ih w rfl)
  have he : i = spinNode hn := Fin.ext (by simp [spinNode]; omega)
  subst i
  refine ⟨ih y (by rw [← e,add_comm]; rfl), fun z d => ?_⟩
  exact add_pair hn hk add x z (by rw [d,← e]; rfl) hx

end CatLib.WZW.TypeB
