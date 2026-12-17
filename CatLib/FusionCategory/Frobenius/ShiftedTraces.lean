/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:17:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankOneCycles
public import CatLib.FusionCategory.Frobenius.ReflectionPair

/-! # Trace tests for scalar shifts of rank-one operators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

def Tests (S : Set M) (n : ℕ) : Prop :=
  ∀ l : List M, (∀ X ∈ l, X ∈ S) → l.length ≤ n → IsIntegral ℤ (tr l.prod)

def Shift (S T : Set M) : Prop :=
  ∀ X ∈ S, ∃ Y ∈ T, ∃ a : ℂ, IsIntegral ℤ a ∧ X = Y + a • 1

variable {S T : Set (End ℂ V)} {n : ℕ}

omit [FiniteDimensional ℂ V] in
theorem Shift.tests (h : Shift S T) (test : Tests T n) : Tests S n := by
  suffices ∀ l : List M, (∀ X ∈ l, X ∈ S) → ∀ p : List M, (∀ X ∈ p, X ∈ T) →
      p.length + l.length ≤ n → IsIntegral ℤ (tr (p.prod * l.prod)) by
    exact fun l hl len => by simpa using this l hl [] (by simp) (by simpa using len)
  intro l
  induction l with
  | nil =>
    intro _ p hp len
    simpa using test p hp (by simpa using len)
  | cons X l ih =>
    intro hl p hp len
    obtain ⟨Y,hy,a,ha,e⟩ := h X (hl X List.mem_cons_self)
    have sub := fun Z hz => hl Z (List.mem_cons_of_mem X hz)
    rw [List.length_cons] at len
    have t := ih sub (p ++ [Y]) (by simp only [List.mem_append,List.mem_singleton]; grind) (by simp; omega)
    rw [List.prod_append,List.prod_singleton,mul_assoc] at t
    rw [List.prod_cons,e,add_mul,smul_mul_assoc,one_mul,mul_add,mul_smul_comm,map_add,map_smul,
      smul_eq_mul]
    exact t.add (ha.mul (ih sub p hp (by omega)))

def deviations (S : Set M) : Set M :=
  {R | RankOneOrZero R ∧ ∃ X ∈ S, ∃ a : ℂ, IsIntegral ℤ a ∧ X = R + a • 1}

omit [FiniteDimensional ℂ V] in
theorem deviations_rank (X : M) (h : X ∈ deviations S) : RankOneOrZero X := h.1

omit [FiniteDimensional ℂ V] in
theorem to_deviations (h : ∀ X ∈ S, ScalarPlusRankOne X) : Shift S (deviations S) := by
  intro X hx
  obtain ⟨a,m,u,φ,hm,pa,e⟩ := h X hx
  have ha : IsIntegral ℤ a := IsIntegral.of_pow hm (by rw [pa]; exact isIntegral_one)
  rw [add_comm] at e
  exact ⟨_,⟨⟨u,φ,rfl⟩,X,hx,a,ha,e⟩,a,ha,e⟩

omit [FiniteDimensional ℂ V] in
theorem from_deviations (S : Set M) : Shift (deviations S) S := by
  rintro R ⟨_,X,hX,a,ha,e⟩
  exact ⟨X,hX,-a,ha.neg,by rw [e,neg_smul,add_neg_cancel_right]⟩

theorem shifted_traces (h : ∀ X ∈ S, ScalarPlusRankOne X)
    (test : Tests (deviations S) (finrank ℂ V)) (m : ℕ) : Tests S m :=
  (to_deviations h).tests fun l hl _ => trace_rank_one _ deviations_rank test l hl

theorem trace_cutoff (h : ∀ X ∈ S, ScalarPlusRankOne X)
    (test : Tests S (finrank ℂ V)) (m : ℕ) : Tests S m :=
  shifted_traces h ((from_deviations S).tests test) m

omit [FiniteDimensional ℂ V] in
theorem commute_deviations {R Q : M} {a b : ℂ}
    (c : Commute (R + a • 1) (Q + b • 1)) : Commute R Q := by
  have t := c.sub_left ((Commute.one_left _).smul_left a)
  rw [add_sub_cancel_right] at t
  have u := t.sub_right ((Commute.one_right _).smul_right b)
  rwa [add_sub_cancel_right] at u

def TriangleFree (S : Set M) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, Commute X Y ∨ Commute Y Z ∨ Commute Z X

omit [FiniteDimensional ℂ V] in
theorem TriangleFree.deviations (h : TriangleFree S) : TriangleFree (RankOneUpdate.deviations S) := by
  rintro R ⟨_,X,hX,a,_,e⟩ Q ⟨_,Y,hY,b,_,f⟩ P ⟨_,Z,hZ,c,_,g⟩
  have t := h X hX Y hY Z hZ
  rw [e,f,g] at t
  exact t.imp commute_deviations (Or.imp commute_deviations commute_deviations)

theorem rank_one_commuting {X Y : M} (hx : RankOneOrZero X) (hy : RankOneOrZero Y)
    (c : Commute X Y) : X*Y = 0 ∨ X*Y = tr Y • X := by
  obtain ⟨u,φ,rfl⟩ := hx
  obtain ⟨w,ψ,rfl⟩ := hy
  by_cases zero : φ w = 0
  · left
    ext x
    simp [End.mul_apply,LinearMap.smulRight_apply,map_smul,zero]
  right
  have eq := LinearMap.congr_fun c.eq w
  simp only [End.mul_apply,LinearMap.smulRight_apply,map_smul] at eq
  have e : ψ w • u = ψ u • w := by
    apply smul_right_injective V zero
    exact (smul_comm _ _ _).trans eq
  rw [c.eq,LinearMap.trace_smulRight]
  ext x
  simp only [End.mul_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,map_smul]
  rw [← e,smul_comm]

theorem three (h : ∀ X ∈ S, RankOneOrZero X) (no : TriangleFree S)
    (two : Tests S 2) : Tests S 3 := by
  have step (X Y Z : M) (hx : X ∈ S) (hy : Y ∈ S) (hz : Z ∈ S) (c : Commute X Y) :
      IsIntegral ℤ (tr (X * (Y * Z))) := by
    rw [← mul_assoc]
    rcases rank_one_commuting (h _ hx) (h _ hy) c with e|e
    · rw [e,zero_mul,map_zero]; exact isIntegral_zero
    rw [e,smul_mul_assoc,map_smul,smul_eq_mul]
    exact (show IsIntegral ℤ (tr Y) by simpa using two [Y] (by simp [hy]) (by simp)).mul
      (by simpa using two [X,Z] (by simp [hx,hz]) (by simp))
  intro l hl len
  by_cases small : l.length ≤ 2
  · exact two l hl small
  obtain ⟨X,Y,Z,rfl⟩ : ∃ X Y Z, l = [X,Y,Z] := by
    rcases l with _|⟨X,_|⟨Y,_|⟨Z,_|⟨W,l⟩⟩⟩⟩ <;> simp_all
    omega
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true] at hl
  obtain ⟨hx,hy,hz⟩ := hl
  rw [List.prod_cons,List.prod_cons,List.prod_singleton]
  rcases no X hx Y hy Z hz with c|c|c
  · exact step X Y Z hx hy hz c
  · rw [LinearMap.trace_mul_comm,mul_assoc]; exact step Y Z X hy hz hx c
  rw [← mul_assoc,LinearMap.trace_mul_comm]; exact step Z X Y hz hx hy c

theorem trace_small (h : ∀ X ∈ S, ScalarPlusRankOne X) (no : TriangleFree S)
    (two : Tests S 2) (le : finrank ℂ V ≤ 3) (m : ℕ) : Tests S m :=
  shifted_traces h (fun l hl len => three deviations_rank no.deviations
    ((from_deviations S).tests two) l hl (len.trans le)) m

end CatLib.Frobenius.RankOneUpdate
