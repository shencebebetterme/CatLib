/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:28:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicExamplePowers

/-! # Generated subrings and strict growth of the chain in Example 11.2 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n : ℕ} [NeZero n]

/-- A based subring, in the natural simple labels. -/
structure Closed (E : Set (Label n)) : Prop where
  has_unit : unit n ∈ E
  dual_mem : ∀ {x}, x ∈ E → dual x ∈ E
  mul_mem : ∀ {x y z}, x ∈ E → y ∈ E → coeff x y z ≠ 0 → z ∈ E

theorem closed_reindex {r} (e : Fin r ≃ Label n) (S : Finset (Fin r))
    (h : (table e).Closed (e.symm (unit n)) (fun i => e.symm (dual (e i))) S) :
    Closed {x | e.symm x ∈ S} := by
  refine ⟨h.1,?_,?_⟩
  · intro x hx
    simpa using h.2.1 (e.symm x) hx
  · intro x y z hx hy hz
    exact h.2.2 (e.symm x) hx (e.symm y) hy (e.symm z) (by simpa [table] using hz)

def generated (P : Set (Label n)) : Set (Label n) := {x | ∀ E, Closed E → P ⊆ E → x ∈ E}

theorem subset_generated (P : Set (Label n)) : P ⊆ generated P :=
  fun _ hx _ _ he => he hx

theorem generated_closed (P : Set (Label n)) : Closed (generated P) where
  has_unit _ h _ := h.has_unit
  dual_mem {_} hx E h he := h.dual_mem (hx E h he)
  mul_mem {_ _ _} hx hy hz E h he := h.mul_mem (hx E h he) (hy E h he) hz

theorem generated_eq {P : Set (Label n)} (h : Closed P) : generated P = P :=
  Set.Subset.antisymm (fun _ hx => hx _ h Set.Subset.rfl) (subset_generated P)

theorem coeff_grade {x y z : Label n} (h : coeff x y z ≠ 0) : z.1 = x.1 + y.1 := by
  by_contra! he
  exact h (by simp [coeff,Ne.symm he])

theorem coeff_slot {x y z : Label n} (h : coeff x y z ≠ 0) (i : Fin n) :
    localCoeff (x.2 i) (shift x.1 y.2 i) (z.2 i) ≠ 0 := by
  intro he
  apply h
  rw [coeff,ite_eq_left (coeff_grade h).symm]
  exact Finset.prod_eq_zero (Finset.mem_univ i) he

theorem outside_support {s : Finset (Fin n)} {x y z : Label n} (hx : x ∈ sector s)
    (h : coeff x y z ≠ 0) (i : Fin n) (hi : i ∉ s) : z.2 i = y.2 i := by
  have h' := coeff_slot h i
  rw [hx.1,shift_zero,hx.2 i hi,Pi.zero_apply,local_laws.leftUnit] at h'
  by_contra! ne
  exact h' (ite_eq_right (Ne.symm ne))

theorem sector_closed (s : Finset (Fin n)) : Closed (sector s) where
  has_unit := ⟨rfl,fun _ _ => rfl⟩
  dual_mem {x} hx := by
    simpa [dual,hx.1,sector,cube] using hx.2
  mul_mem {x y z} hx hy h := by
    refine ⟨by rw [coeff_grade h,hx.1,hy.1,add_zero],fun i hi => ?_⟩
    exact (outside_support hx h i hi).trans (hy.2 i hi)

def localPart (x : Label n) := generated {z | coeff x (dual x) z ≠ 0}

theorem local_sector (g : Fin n) (s : Finset (Fin n)) :
    localPart (g,standard s) = sector s := by
  simp only [localPart,square_coeff,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not,
    Set.ofPred_mem_eq]
  exact generated_eq (sector_closed s)

theorem local_X : localPart (X n) = sector {0} := local_sector _ _

theorem local_dual_X : localPart (dual (X n)) = sector {-1} := by
  rw [dual_X,local_sector]

/-- Coefficients of Wₖ = Xᵏ(X*)ᵏ in CatLib's integral based ring. -/
def W (n : ℕ) [NeZero n] (k : ℕ) (z : Label n) : ℤ :=
  let e := (Fintype.equivFin (Label n)).symm
  (laws e).basis.repr (basis e (X n)^k * basis e (dual (X n))^k) (e.symm z)

def D (n : ℕ) [NeZero n] (k : ℕ) := generated {z | W n k z ≠ 0}

theorem W_eq (k : ℕ) (hk : k ≤ n) (z : Label n) :
    W n k z = if z ∈ sector (initial n k) then 1 else 0 :=
  W_coeff (Fintype.equivFin (Label n)).symm k hk z

theorem D_eq (k : ℕ) (hk : k ≤ n) : D n k = sector (initial n k) := by
  simp only [D,W_eq k hk,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not,Set.ofPred_mem_eq]
  exact generated_eq (sector_closed _)

theorem D_mass (k : ℕ) (hk : k ≤ n) : mass (D n k) = 6^k := by
  rw [D_eq k hk,sector_mass,initial_card k hk]

theorem D_strict (k : ℕ) (hk : k < n) : D n k ⊂ D n (k+1) := by
  have h : D n k ⊆ D n (k+1) := by
    rw [D_eq _ hk.le,D_eq _ hk]
    intro x hx
    refine ⟨hx.1,fun i hi => hx.2 i ?_⟩
    simp only [mem_initial] at hi ⊢
    omega
  refine ⟨h,fun hr => ?_⟩
  have e := congrArg mass (Set.Subset.antisymm h hr)
  rw [D_mass _ hk.le,D_mass _ hk,pow_succ] at e
  have : 0 < (6:ℕ)^k := by positivity
  omega


end CatLib.Frobenius.CyclicExample
