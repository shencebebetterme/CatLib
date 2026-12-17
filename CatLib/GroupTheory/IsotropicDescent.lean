/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:00:22 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceKernel

/-! # Descending an abelian cocycle along an isotropic subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open scoped Classical
variable {E A : Type*} [CommGroup E] [CommGroup A] {L : Subgroup E}
  {ω : E → E → E → A} {c : E → E → A}
set_option maxHeartbeats 600000

theorem Laws.change (v : Laws ω c) (j : E → E → A) :
    Laws (fun x y z => ω x y z / associatorCoboundary j x y z)
      (fun x y => c x y / (j y x / j x y)) :=
  (show cocycles E A from (⟨(ω,c),v⟩ : cocycles E A) / boundary E A j).property

/-- A choice of representatives, normalized at the identity. -/
structure Representatives (L : Subgroup E) where
  r : E → E
  one : r 1 = 1
  same (x l : E) (hl : l ∈ L) : r (x*l) = r x
  mem (x : E) : x / r x ∈ L

namespace Representatives

def choose (L : Subgroup E) : Representatives L := by
  let s (q : E ⧸ L) : E := if q = 1 then 1 else q.out
  have sec (q : E ⧸ L) : (s q : E ⧸ L) = q := by
    by_cases e : q = 1
    · simp [s,e]
    · simp [s,e]
  refine ⟨fun x => s x,by simp [s],?_,?_⟩
  · intro x l hl
    rw [QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff l).mpr hl,mul_one]
  · intro x
    rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_div,sec,div_self']

variable (R : Representatives L)

def a (x : E) : E := x / R.r x

theorem a_mem (x : E) : R.a x ∈ L := R.mem x

theorem decomp (x : E) : R.r x * R.a x = x := mul_div_cancel _ _

theorem a_mul (x l : E) (hl : l ∈ L) : R.a (x*l) = R.a x * l := by
  rw [a,a,R.same x l hl,mul_div_right_comm]

theorem trivial {l : E} (hl : l ∈ L) : R.r l = 1 := by
  simpa [R.one] using R.same 1 l hl

theorem a_of_mem {l : E} (hl : l ∈ L) : R.a l = l := by rw [a,R.trivial hl,div_one]

include R in
/-- First trivialize the entire restriction to L by the trace theorem. -/
theorem restrict [Finite L] (v : Laws ω c) (diag : ∀ l ∈ L, c l l = 1) :
    ∃ (α : E → E → E → A) (b : E → E → A), Laws α b ∧
      (∀ x, b x x = c x x) ∧ (∀ l ∈ L, ∀ m ∈ L, ∀ n ∈ L, α l m n = 1) ∧
      (∀ l ∈ L, ∀ m ∈ L, b l m = 1) := by
  let w : cocycles E A := ⟨(ω,c),v⟩
  obtain ⟨j,t⟩ := exists_boundary (pull L.subtype w) (fun x => diag x x.property)
  let a (x : E) : L := ⟨R.a x,R.mem x⟩
  have eq (l : E) (hl : l ∈ L) : (a l).val = l := R.a_of_mem hl
  refine ⟨_,_,v.change (fun x y => j (a x) (a y)),by simp,?_,?_⟩
  · intro l hl m hm n hn
    have h := congrArg (fun u : cocycles L A => u.val.1 (a l) (a m) (a n)) t
    change associatorCoboundary j (a l) (a m) (a n) = ω (a l) (a m) (a n) at h
    have e (x y : E) (hx : x ∈ L) (hy : y ∈ L) : a (x*y) = a x * a y :=
      Subtype.ext (by rw [eq _ (L.mul_mem hx hy),Subgroup.coe_mul,eq x hx,eq y hy])
    rw [eq l hl,eq m hm,eq n hn] at h
    rw [div_eq_one,← h]
    simp only [associatorCoboundary,e l m hl hm,e m n hm hn]
  · intro l hl m hm
    have h := congrArg (fun u : cocycles L A => u.val.2 (a l) (a m)) t
    change j (a m) (a l) / j (a l) (a m) = c (a l) (a m) at h
    rw [eq l hl,eq m hm] at h
    exact div_eq_one.mpr h.symm

include R

theorem lastTwo (v : Laws ω c)
    (t : ∀ l ∈ L, ∀ m ∈ L, ∀ n ∈ L, ω l m n = 1)
    (u : ∀ l ∈ L, ∀ m ∈ L, c l m = 1) :
    ∃ (α : E → E → E → A) (b : E → E → A), Laws α b ∧
      (∀ x, b x x = c x x) ∧ (∀ x, ∀ l ∈ L, ∀ m ∈ L, α x l m = 1) ∧
      (∀ l ∈ L, ∀ m ∈ L, b l m = 1) := by
  let j x y := (ω (R.r x) (R.a x) y)⁻¹
  have jL (l m : E) (hl : l ∈ L) (hm : m ∈ L) : j l m = 1 := by
    simp [j,R.trivial hl,R.a_of_mem hl,t 1 L.one_mem l hl m hm]
  refine ⟨_,_,v.change j,by simp,?_,?_⟩
  · intro x l hl m hm
    have h := v.pentagon (R.r x) (R.a x) l m
    rw [R.decomp,t _ (R.a_mem x) l hl m hm,mul_one] at h
    rw [div_eq_one,associatorCoboundary,jL l m hl hm,one_mul]
    simp only [j,R.same x l hl,R.a_mul x l hl]
    apply Additive.ofMul.injective
    replace h := congrArg Additive.ofMul h
    simp only [ofMul_mul,ofMul_div,ofMul_inv] at h ⊢
    linear_combination (norm := abel) h
  · intro l hl m hm
    rw [jL l m hl hm,jL m l hm hl,u l hl m hm,div_one,div_one]

/-- A second cochain makes the third variable insensitive to L. The
extra unit factor handles a possibly unnormalized input. -/
theorem last (v : Laws ω c) (t : ∀ x, ∀ l ∈ L, ∀ m ∈ L, ω x l m = 1)
    (u : ∀ l ∈ L, ∀ m ∈ L, c l m = 1) :
    ∃ (α : E → E → E → A) (b : E → E → A), Laws α b ∧
      (∀ x, b x x = c x x) ∧ (∀ x y, ∀ l ∈ L, α x y l = 1) ∧
      (∀ l ∈ L, ∀ m ∈ L, b l m = 1) ∧ IsNormalizedAssociator α := by
  let j x y := ω x (R.r y) (R.a y) * ω 1 1 (R.r y)
  have jL (x l : E) (hl : l ∈ L) : j x l = 1 := by
    simp [j,R.trivial hl,R.a_of_mem hl,t x 1 L.one_mem l hl,t 1 1 L.one_mem 1 L.one_mem]
  refine ⟨_,_,v.change j,by simp,?_,?_,(v.change j).pentagon.normalized_of_middle ?_⟩
  · intro x y l hl
    have h := v.pentagon x (R.r y) (R.a y) l
    rw [R.decomp,t _ _ (R.a_mem y) l hl,t _ _ (R.a_mem y) l hl,mul_one,one_mul] at h
    rw [div_eq_one,associatorCoboundary,jL y l hl,jL (x*y) l hl,one_mul,one_mul]
    simp only [j,R.same y l hl,R.a_mul y l hl]
    apply Additive.ofMul.injective
    replace h := congrArg Additive.ofMul h
    simp only [ofMul_mul,ofMul_div] at h ⊢
    linear_combination (norm := abel) -h
  · intro l hl m hm
    rw [jL l m hm,jL m l hl,u l hl m hm,div_one,div_one]
  · intro x y
    have h := v.pentagon 1 1 (R.r y) (R.a y)
    rw [one_mul,one_mul,R.decomp,mul_assoc,mul_left_comm (ω 1 1 (R.r y)),mul_left_cancel_iff] at h
    rw [div_eq_one,associatorCoboundary,one_mul,mul_one,jL x 1 L.one_mem,mul_one,
      mul_div_cancel_right]
    have e := v.pentagon.unit_scalars x y
    rw [t x 1 L.one_mem 1 L.one_mem,← div_eq_mul_inv,div_eq_one] at e
    rw [e,h]
    exact mul_comm _ _

/-- Use the braiding to move the last-variable trivialization to the
middle and first variables while retaining the same quadratic form. -/
theorem allSlots (v : Laws ω c) (t : ∀ x y, ∀ l ∈ L, ω x y l = 1)
    (u : ∀ l ∈ L, ∀ m ∈ L, c l m = 1) (n : IsNormalizedAssociator ω) :
    ∃ (α : E → E → E → A) (b : E → E → A), Laws α b ∧
      (∀ x, b x x = c x x) ∧ (∀ x y, ∀ l ∈ L, α x y l = 1) ∧
      (∀ x y, ∀ l ∈ L, α x l y = 1) ∧ (∀ x y, ∀ l ∈ L, α l x y = 1) ∧
      (∀ x, ∀ l ∈ L, b x l = 1) := by
  have last (x y z l : E) (hl : l ∈ L) : ω x y (z*l) = ω x y z := by
    simpa only [t _ _ l hl,one_mul,mul_one] using v.pentagon x y z l
  have col (y l m : E) (hm : m ∈ L) :
      ω l m y * c y (l*m) = c y m * c y l := by
    simpa only [t _ _ m hm,mul_one] using v.hexagon_right y l m
  let j x y := c y (R.a x) / ω (R.r x) (R.a x) y
  have jl (x l : E) (hl : l ∈ L) : j x l = 1 := by
    unfold j
    rw [u l hl _ (R.a_mem x),t _ _ l hl,div_one]
  have lj (l y : E) (hl : l ∈ L) : j l y = c y l := by
    simp only [j,R.trivial hl,R.a_of_mem hl,n.left,div_one]
  have jlast (x y l : E) (hl : l ∈ L) : j x (y*l) = j x y := by
    have e := v.hexagon_left y l (R.a x)
    simp only [t _ _ l hl,t _ _ _ (R.a_mem x),u l hl _ (R.a_mem x),inv_one,
      one_mul,mul_one] at e
    simp only [j,e,last _ _ _ l hl]
  have jfirst (x y l : E) (hl : l ∈ L) :
      j (x*l) y = j x y * (c y l / ω x l y) := by
    have p := v.pentagon (R.r x) (R.a x) l y
    rw [R.decomp,mul_comm l y,last _ _ _ l hl,t _ _ l hl,one_mul] at p
    have q := col y (R.a x) l hl
    apply Additive.ofMul.injective
    replace p := congrArg Additive.ofMul p
    replace q := congrArg Additive.ofMul q
    simp only [j,R.same x l hl,R.a_mul x l hl,ofMul_mul,ofMul_div] at p q ⊢
    linear_combination (norm := abel) p + q
  let α x y z := ω x y z / associatorCoboundary j x y z
  let b x y := c x y / (j y x / j x y)
  have r (x y : E) : ∀ l ∈ L, α x y l = 1 := by
    intro l hl
    simp only [α,associatorCoboundary,t _ _ l hl,jlast _ _ l hl,jl _ l hl,one_mul,div_self']
  have m (x y : E) : ∀ l ∈ L, α x l y = 1 := by
    intro l hl
    unfold α
    rw [div_eq_one,associatorCoboundary,lj _ _ hl,jfirst _ _ _ hl,
      jl _ _ hl,mul_one,mul_comm l y,jlast _ _ _ hl]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  have e (x : E) : ∀ l ∈ L, b x l = 1 := by
    intro l hl
    simp only [b,jl x l hl,lj l x hl,div_one,div_self']
  refine ⟨α,b,v.change j,by simp [b],r,m,?_,e⟩
  intro x y l hl
  have w : Laws α b := v.change j
  simpa only [e _ l hl,r _ _ l hl,m _ _ l hl,inv_one,mul_one,one_mul,inv_eq_one] using
    w.hexagon_left x y l

/-- Every isotropic finite subgroup admits an adapted representative. -/
theorem adapted [Finite L] (v : Laws ω c) (diag : ∀ l ∈ L, c l l = 1) :
    ∃ (α : E → E → E → A) (b : E → E → A), Laws α b ∧
      (∀ x, b x x = c x x) ∧ (∀ x y, ∀ l ∈ L, α x y l = 1) ∧
      (∀ x y, ∀ l ∈ L, α x l y = 1) ∧ (∀ x y, ∀ l ∈ L, α l x y = 1) ∧
      (∀ x, ∀ l ∈ L, b x l = 1) := by
  obtain ⟨_,_,v₁,d₁,t₁,u₁⟩ := R.restrict v diag
  obtain ⟨_,_,v₂,d₂,t₂,u₂⟩ := R.lastTwo v₁ t₁ u₁
  obtain ⟨_,_,v₃,d₃,t₃,u₃,n⟩ := R.last v₂ t₂ u₂
  obtain ⟨_,_,w,d,h⟩ := R.allSlots v₃ t₃ u₃ n
  exact ⟨_,_,w,fun x => (d x).trans ((d₃ x).trans ((d₂ x).trans (d₁ x))),h⟩

end Representatives
end CatLib.AbelianThreeCocycle
