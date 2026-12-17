/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:13:32 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.CrossingData

/-! # Reconstruction identities for the vector and vacuum projections -/

@[expose] public section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Coef

private theorem distinct : Function.Injective b := by
  have ep (i : Path) : (root ((phase (pathTarget i))%24)).val = b i :=
    (root_val _).trans (u_val _)
  have chk : ∀ i j, i ≠ j → unit (root ((phase (pathTarget i))%24) -
      root ((phase (pathTarget j))%24)) = true := by decide +kernel
  intro i j e
  by_contra bad
  have n := ne (chk i j bad)
  rw [sub,ep,ep,e,sub_self] at n
  exact n rfl

private theorem distinct_den : ∀ a i j, active a i → active a j → (¬ paired a ∨ i = j) →
    ExceptionalFour.den a i j ≠ 0 := by
  have chk : ∀ a i j, active a i → active a j → (¬ paired a ∨ i = j) →
      unit (1 - root 1 * m a i j) = true := by decide +kernel
  intro a i j hi hj he
  simpa only [sub,one,mul,root_one,eval_m,ExceptionalFour.den] using ne (chk a i j hi hj he)

private theorem off_diag : ∀ a i, external a → active a i →
    g a i * (ExceptionalFour.ratio a i i * g a i) ≠ 1 := by
  have chk : ∀ a i, external a → active a i →
      unit (diag a i * (m a i i * diag a i) - 1) = true := by decide +kernel
  intro a i ha hi
  simpa only [sub,one,mul,eval_m,eval_diag,sub_ne_zero] using ne (chk a i ha hi)

private theorem cauchy : ∀ a i, external a → active a i →
    ∑ j, ExceptionalFour.f a i j * (skein e1 * (p a j).val) = e1 - g a i := by
  have chk : ∀ a i, external a → active a i →
      (total (fun j => f a i j * (mu * p a j)) - (root 9 - diag a i)).vanishes = true := by
    decide +kernel
  intro a i ha hi
  simpa only [total_val,mul,eval_f,mu_val,sub,e1_val,eval_diag] using eq (chk a i ha hi)

private theorem weighted : ∀ i, ∑ a, D a * (p a i).val = D (pathTarget i) := by
  have chk : ∀ i, (total (fun a => mdim a * p a i) - mdim (pathTarget i)).vanishes = true := by
    decide +kernel
  intro i
  simpa only [total_val,mul,mdim_val] using eq (chk i)

private def signed (ε : Path → Bool) :=
  total fun i => (if ε i then 1 else -1 : Coef) * r i * w i

private theorem signs (ε : Path → Bool) (e : (∑ i, (if ε i then 1 else -1 : ℂ) *
    (r i).val * (w i).val) = 0) : ∀ i j, ε i = ε j := by
  have chk : ∀ a b c d x y : Bool,
      (∀ i j : Path, ![a,b,c,d,x,y] i = ![a,b,c,d,x,y] j) ∨
      unit (signed ![a,b,c,d,x,y]) = true := by decide +kernel
  have rep : ![ε 0,ε 1,ε 2,ε 3,ε 4,ε 5] = ε := by funext i; fin_cases i <;> rfl
  have ok := chk (ε 0) (ε 1) (ε 2) (ε 3) (ε 4) (ε 5)
  rw [rep] at ok
  refine ok.resolve_right fun bad => ne bad ?_
  simpa only [signed,total_val,mul,apply_ite val,neg,one] using e

theorem arithmetic : Arithmetic (fun a i => (p a i).val) (fun i => (w i).val)
    (fun i => (r i).val) H where
  inj := distinct
  mu := mu_val ▸ ne (x := mu) (by decide +kernel)
  denom := distinct_den
  off := off_diag
  pad a i ha := of_vanishes ((show ∀ a i, ¬active a i → (p a i).vanishes = true
    by decide +kernel) a i ha)
  absent a i ha := of_vanishes ((show ∀ a i, paired a → (p a i).vanishes = true
    by decide +kernel) a i ha)
  cauchy := cauchy
  vacuum i := by
    have chk : ∀ j, (mdim 6 * w j * mdim 1 - mdim (pathTarget j)).vanishes = true := by
      decide +kernel
    simpa only [mul,mdim_val] using eq (chk i)
  trace := weighted
  rne i := ne (r_unit i)
  square i j := by
    have chk : ∀ i j, (p 6 i * w j * (r j * r j) -
        p 6 j * w i * (r i * r i)).vanishes = true := by decide +kernel
    simpa only [mul,sq] using eq (chk i j)
  signs := signs
  support a i j inactive := by
    have hf : ¬(active a i ∧ active a j) := not_and_or.mpr inactive
    simp [H,h,hf]
  ordinary := ordinary
  returning := returning
  pair_diag a i ha hi := by simp [H,h,ha,hi,eval_diag]
  pair_ne a i j ha hi hj he := by
    have chk : ∀ a i j, paired a → active a i → active a j → i ≠ j →
        unit (h a i j) = true := by decide +kernel
    exact ne (chk a i j ha hi hj he)
  pair_inv a i ha hi := by
    have chk : ∀ a i, paired a → active a i →
        (total (fun k => h a i k * (m a k i * h a k i)) - 1).vanishes = true := by decide +kernel
    simpa only [total_val,mul,eval_m,H,Matrix.of_apply,one] using eq (chk a i ha hi)

end Coef
end CatLib.WZW.ExceptionalFour
