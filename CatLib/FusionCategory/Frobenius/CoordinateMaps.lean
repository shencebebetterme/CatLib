/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:16:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnitCoordinates
public import CatLib.FusionCategory.Frobenius.SuccessiveLifts

/-! # Maps on lifted charts and their uniqueness -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S : Subring K} {x y : R} {m n : ℕ}
variable {J : Type} {z : J → R} {T : Subring K}

omit [Fact p.Prime] [CharP K p] in
theorem layer_map (e : R →+* R) (L : Levels p r T)
    (res : ∀ x, r x ∈ S → r (e x) ∈ T) (m : ∀ j, e (z j) ∈ L.regular) (n : ℕ) :
    layer p r z S n ≤ (L.ring n).comap e := by
  match n with
  | 0 => rw [L.start]; exact fun _ _ => Subring.mem_top _
  | 1 => rw [L.first]; exact fun x h => res x h
  | n+2 =>
    have ih := layer_map e L res m (n+1)
    refine step_le (fun j => L.all_iff.mp (m j) _) ?_ ?_
    · intro x h
      rw [Subring.mem_comap,map_pow]
      exact L.power (ih h)
    intro x h
    rw [Subring.mem_comap,map_mul,map_natCast]
    exact L.mul (ih h)

omit [Fact p.Prime] in
theorem layer_agree (red : Reduction p r) (e g : R →+* R)
    (res : ∀ x, r x ∈ S → r (e x) = r (g x)) (h : ∀ j, e (z j) = g (z j))
    (n : ℕ) : ∀ x ∈ layer p r z S n, (p:R)^n ∣ e x - g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      intro x hx
      rw [pow_one,← red.ker,map_sub,res x hx,sub_self]
    | succ n =>
      let q := Ideal.Quotient.mk (Ideal.span {(p:R)^(n+2)})
      let M := RingHom.eqLocus (q.comp e) (q.comp g)
      have iff (x) : x ∈ M ↔ (p:R)^(n+2) ∣ e x - g x :=
        Ideal.Quotient.eq.trans Ideal.mem_span_singleton
      have sub : layer p r z S (n+2) ≤ M := by
        refine step_le (fun j => (iff _).mpr (by rw [h,sub_self]; exact dvd_zero _)) ?_ ?_
        · intro x hx
          rw [iff,map_pow,map_pow]
          exact gain red (ih x hx)
        intro x hx
        rw [iff,map_mul,map_mul,map_natCast,map_natCast,← mul_sub,pow_succ']
        exact mul_dvd_mul_left _ (ih x hx)
      exact fun x hx => (iff x).mp (sub hx)

omit [Fact p.Prime] in
theorem agree [IsAdicComplete (Ideal.span {(p:R)}) R]
    (red : Reduction p r) (e g : R →+* R) (res : ∀ x, r x ∈ S → r (e x) = r (g x))
    (h : ∀ j, e (z j) = g (z j)) (reg : ∀ n, x ∈ layer p r z S n) :
    e x = g x := by
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p:R)})]
  simp only [smul_eq_mul,Ideal.mul_top,SModEq.sub_mem,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact fun n => layer_agree red e g res h n x (reg n)

omit [Fact p.Prime] in
theorem agree_tame [IsAdicComplete (Ideal.span {(p:R)}) R] [IsDomain R]
    (red : Reduction p r) (e g : R →+* R) (res : ∀ x, r x ∈ S → r (e x) = r (g x))
    (u : (m:K) ≠ 0) (unit : ∀ j, r (g (z j)) ≠ 0)
    (mem : ∀ j, r (z j) ∈ S) (h : ∀ j, e (z j ^ m) = g (z j ^ m))
    (reg : ∀ n, x ∈ layer p r z S n) : e x = g x :=
  agree red e g res (fun j => root_unique (by rw [← map_pow,← map_pow,h])
    (res _ (mem j)) (unit j) u) reg

end CatLib.Frobenius.External.Companion.Specialization
