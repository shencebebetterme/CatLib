/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:02:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeletionComparison

/-! # The coloring fixes the deleted point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon FourStrands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}


abbrev x : P := adjacentTwist id 0
abbrev y : P := adjacentTwist id 1

theorem x_val : x.val = Three.b ^ 2 := by
  change twist (strand 3) 0 2 = _
  rw [twist_two]; rfl

theorem y_val : y.val = Three.a ^ 2 := by
  change twist (strand 3) 1 2 = _
  rw [twist_two]; rfl

def pureDisk (w : Fin 4 → I) {g : GroupOn 4} (h : DiskTwist g) : Pure w :=
  ⟨⟨g,pure_le_stabilizer w h.pure⟩,h.pure⟩

theorem lift_pair (w : Fin 4 → I) (j : Sheet) :
    (∃ u, restrictPure w j u = x) ∧ (∃ v, restrictPure w j v = y) := by
  have surj {t : P} {g : GroupOn 4} (h : DiskTwist g) (e : cut g j = t.val) :
      ∃ u, restrictPure w j u = t := ⟨pureDisk w h,Subtype.ext e⟩
  constructor
  · cases j with
    | none => apply surj (interval_twist 4 0 2 (by decide)); rw [cut_A,x_val]; rfl
    | some i =>
      by_cases k : i.val < 2
      · apply surj (interval_twist 4 0 3 (by decide))
        rw [cut_D,x_val]
        fin_cases i <;> first | rfl | simp at k
      apply surj (interval_twist 4 0 2 (by decide))
      rw [cut_A,x_val]
      fin_cases i <;> first | rfl | simp at k
  cases j with
  | none => apply surj (interval_twist 4 1 2 (by decide)); rw [cut_B,y_val]; rfl
  | some i =>
    by_cases k : i.val < 2
    · apply surj (interval_twist 4 2 2 (by decide))
      rw [cut_C,y_val]
      fin_cases i <;> first | rfl | simp at k
    apply surj (interval_twist 4 1 3 (by decide))
    rw [cut_E,y_val]
    fin_cases i <;> first | rfl | simp at k

local notation "M" => End ℂ V
variable (ρ : Representation ℂ (stabilizer w) V)

theorem fix_iff (g : stabilizer w) (X : M) :
    (adjoint ρ g).val X = X ↔ Commute (ρ g) X := by
  change ρ g * (X * ρ g⁻¹) = X ↔ ρ g * X = X * ρ g
  rw [← mul_assoc]
  constructor
  · intro t
    nth_rw 2 [← t]
    rw [mul_assoc (ρ g * X),← map_mul,inv_mul_cancel,map_one,mul_one]
  intro t
  rw [t,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem scalar_fixed (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {j : Sheet} {f : P →* (End ℂ M)ˣ} (z : f (Three.total id) = 1)
    (fac : ∀ t : Pure w, adjoint ρ t.val = f (restrictPure w j t))
    (X : M) (a : (f x).val X = X) (b : (f y).val X = X) : Scalar X := by
  let K : Subgroup P := {
    carrier := {g | (f g).val X = X}
    one_mem' := by change (f 1).val X = X; rw [map_one]; rfl
    mul_mem' := by
      intro g h hg hh
      change (f (g*h)).val X = X
      rw [map_mul,Units.val_mul,End.mul_apply,show (f h).val X = X from hh]
      exact hg
    inv_mem' := by
      intro g hg
      change (f g⁻¹).val X = X
      calc
        _ = (f g⁻¹).val ((f g).val X) := congrArg _ (Eq.symm hg)
        _ = X := by rw [← End.mul_apply,← Units.val_mul,← map_mul,inv_mul_cancel,map_one]; rfl }
  have top := Three.generate (id : Fin 3 → Fin 3) Function.injective_id K b a (by
    change (f (Three.total id)).val X = X
    rw [z]; rfl)
  apply scalar_of_interval_central ρ irr q
  intro g hg
  let t : Pure w := ⟨g,(show DiskTwist g.val from intervalGenerators_twist w hg).pure⟩
  apply (fix_iff ρ t.val X).mp
  rw [fac]
  exact top (Subgroup.mem_top _)

theorem essential (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (nr : ¬ IntervalReflections ρ)
    {j : Sheet} {f : P →* (End ℂ M)ˣ} (z : f (Three.total id) = 1)
    (fac : ∀ t : Pure w, adjoint ρ t.val = f (restrictPure w j t)) :
    f x ≠ 1 ∧ f y ≠ 1 := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := lift_pair w j
  have self (t : Pure w) : (f (restrictPure w j t)).val (ρ t.val) = ρ t.val := by
    rw [← fac,fix_iff]
  have both (a : f x = 1) (b : f y = 1) : False := by
    apply nr
    intro g hg
    obtain ⟨t,ht⟩ := scalar_fixed ρ irr q z fac (ρ g) (by rw [a]; rfl) (by rw [b]; rfl)
    have cycl := Reflection.quasi_cyclotomic ρ (q g (intervalGenerators_twist w hg))
    obtain ⟨l,ne⟩ := exists_ne (0 : V)
    obtain ⟨m,hm,e⟩ := (cycl t l ne (by rw [ht]; rfl)).exists_pow_eq_one
    exact ⟨t,m,0,0,hm,e,by simp [ht]⟩
  constructor
  · intro a
    apply both a
    rw [← hv,← fac]
    exact trivial_of_scalar ρ (scalar_fixed ρ irr q z fac _ (by rw [a]; rfl) (hv ▸ self v))
  intro b
  apply both _ b
  rw [← hu,← fac]
  exact trivial_of_scalar ρ (scalar_fixed ρ irr q z fac _ (hu ▸ self u) (by rw [b]; rfl))

theorem distinguish (i k : Fin 4) (h : i ≠ k) :
    ∃ g : GroupOn 4, DiskTwist g ∧
      (cut g (some i) = Three.a^2 ∨ cut g (some i) = Three.b^2) ∧
      (cut g (some k) = 1 ∨ cut g (some k) = fullTwist 3) := by
  fin_cases k
  · refine ⟨_,interval_twist 4 1 3 (by decide),.inl ?_,.inr (cut_E _)⟩
    rw [cut_E]
    fin_cases i <;> first | rfl | exact (h rfl).elim
  · by_cases t : i = 0
    · subst i; exact ⟨_,interval_twist 4 1 2 (by decide),.inr (cut_B _),.inl (cut_B _)⟩
    refine ⟨_,interval_twist 4 0 2 (by decide),.inr ?_,.inl (cut_A _)⟩
    rw [cut_A]
    fin_cases i <;> first | rfl | exact (h rfl).elim | exact (t rfl).elim
  · by_cases t : i = 3
    · subst i; exact ⟨_,interval_twist 4 1 2 (by decide),.inl (cut_B _),.inl (cut_B _)⟩
    refine ⟨_,interval_twist 4 2 2 (by decide),.inl ?_,.inl (cut_C _)⟩
    rw [cut_C]
    fin_cases i <;> first | rfl | exact (h rfl).elim | exact (t rfl).elim
  refine ⟨_,interval_twist 4 0 3 (by decide),.inr ?_,.inr (cut_D _)⟩
  rw [cut_D]
  fin_cases i <;> first | rfl | exact (h rfl).elim

theorem fixed (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) (nr : ¬ IntervalReflections ρ)
    {j : Sheet} {f : P →* (End ℂ M)ˣ} (z : f (Three.total id) = 1)
    (fac : ∀ t : Pure w, adjoint ρ t.val = f (restrictPure w j t)) (g : stabilizer w) :
    act g.val j = j := by
  obtain ⟨a,b⟩ := essential ρ irr q nr z fac
  cases j with
  | none => rfl
  | some i =>
    by_contra e
    obtain ⟨h,d,r,s⟩ := distinguish i (endpointPerm 4 g.val i) (fun u => e (congrArg some u.symm))
    let u := pureDisk w d
    let v := pureDisk w (d.conjugate g.val⁻¹)
    have t : cut (g.val⁻¹ * h * (g.val⁻¹)⁻¹) (some i) = 1 ∨
        cut (g.val⁻¹ * h * (g.val⁻¹)⁻¹) (some i) = fullTwist 3 := by
      rw [cut_conj d.pure,inv_inv]
      change cut h (act g.val (some i)) = 1 ∨ cut h (act g.val (some i)) = fullTwist 3 at s
      rcases s with t|t
      · left; rw [t,mul_one,mul_inv_cancel]
      right
      rw [t,← (full_central _).eq,mul_inv_cancel_right]
    have ev : adjoint ρ v.val = 1 := by
      rw [fac]
      rcases t with t|t
      · rw [show restrictPure w (some i) v = 1 from Subtype.ext t,map_one]
      rw [show restrictPure w (some i) v = Three.total id from Subtype.ext t,z]
    have eu : f (restrictPure w (some i) u) = 1 := by
      rw [← fac,show u.val = g*v.val*g⁻¹ by
        rw [show v.val = g⁻¹*u.val*(g⁻¹)⁻¹ from rfl]; group]
      unfold adjoint at *
      rw [map_mul,map_mul,ev,mul_one,← map_mul,mul_inv_cancel,map_one]
    rcases r with t|t
    · rw [show restrictPure w (some i) u = y from Subtype.ext (t.trans y_val.symm)] at eu
      exact b eu
    rw [show restrictPure w (some i) u = x from Subtype.ext (t.trans x_val.symm)] at eu
    exact a eu

end CatLib.Frobenius.External.Forget
