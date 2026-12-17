/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:04:28 +08:00
-/
module

public import CatLib.GroupTheory.QuotientAssociator

/-! # Independence of the quotient associator from all choices -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open scoped Classical
variable {E A : Type*} [CommGroup E] [CommGroup A] {L : Subgroup E}
  {ω : E → E → E → A} {c : E → E → A}
set_option maxHeartbeats 600000
variable {B : Type*} [CommGroup B] {p : E →* B} {q : E → A} {β γ : B → B → B → A}
namespace QuotientTwist
variable [RootableBy A ℕ]

/-- A gauge symmetric along the kernel may be rescaled to be trivial
there. Its differential is unchanged. -/
private theorem rescale (j : E → E → A)
    (symm : ∀ x, ∀ l ∈ L, j l x = j x l)
    (right : ∀ x y, ∀ l ∈ L, associatorCoboundary j x y l = 1) :
    ∃ J : E → E → A, associatorCoboundary J = associatorCoboundary j ∧
      (∀ x, ∀ l ∈ L, J x l = 1) ∧ (∀ x, ∀ l ∈ L, J l x = 1) := by
  have assoc (x y : E) (l : L) : j x y * j (x*y) l = j y l * j x (y*l) := by
    rw [mul_comm]
    exact (div_eq_one.mp (right x y l l.property)).symm
  obtain ⟨g,hg⟩ := exists_gauge_of_symmetric (fun l m : L => j l m)
    (fun x y z => assoc x y z) (fun x y => symm y x x.property)
  let R := Representatives.choose L
  let a (x : E) : L := ⟨R.a x,R.a_mem x⟩
  let t x := j (R.r x) (a x) * g (a x) * g 1
  have tL (l : L) : t l = g l := by
    have e : a l = l := Subtype.ext (R.a_of_mem l.property)
    have z := hg 1 l
    rw [one_mul,Subgroup.coe_one] at z
    unfold t
    rw [e,R.trivial l.property,z]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  have tadd (x : E) (l : L) : t (x*l) = j x l * (t x * t l) := by
    have e : a (x*l) = a x * l := Subtype.ext (R.a_mul x l l.property)
    have h := assoc (R.r x) (a x) l
    rw [show R.r x * (a x).val = x from R.decomp x,hg] at h
    rw [tL l]
    unfold t
    rw [R.same x l l.property,e,Subgroup.coe_mul]
    apply Additive.ofMul.injective
    replace h := congrArg Additive.ofMul h
    simp only [ofMul_mul,ofMul_div] at h ⊢
    linear_combination (norm := abel) -h
  let J x y := j x y * (t x * t y) / t (x*y)
  have e (x : E) (l : E) (hl : l ∈ L) : J x l = 1 :=
    div_eq_one.mpr (tadd x ⟨l,hl⟩).symm
  refine ⟨J,?_,e,fun x l hl => ?_⟩
  · funext x y z
    apply Additive.ofMul.injective
    simp only [J,associatorCoboundary,ofMul_mul,ofMul_div,mul_assoc]
    abel
  · unfold J
    rw [symm x l hl,mul_comm l x,mul_comm (t l) (t x)]
    exact e x l hl

theorem descend_gauge (sur : Function.Surjective p)
    (j : E → E → A) (eq : ∀ x y z, associatorCoboundary j x y z = β (p x) (p y) (p z))
    (n : IsNormalizedAssociator β) (s : ∀ x, ∀ l ∈ p.ker, j l x = j x l) :
    ∃ J, associatorCoboundary J = β := by
  obtain ⟨u,e,r,l⟩ := rescale j s (fun x y z hz => by rw [eq,show p z = 1 from hz,n.right])
  have last (x y m : E) (hm : m ∈ p.ker) : u x (y*m) = u x y := by
    have h := eq x y m
    rw [← e,associatorCoboundary,show p m = 1 from hm,n.right,div_eq_one,r y m hm,r (x*y) m hm,
      one_mul,one_mul] at h
    exact h
  have fst (x y m : E) (hm : m ∈ p.ker) : u (x*m) y = u x y := by
    have h := eq x m y
    rw [← e,associatorCoboundary,show p m = 1 from hm,n.middle,div_eq_one,l y m hm,r x m hm,
      one_mul,mul_one,mul_comm m y,last x y m hm] at h
    exact h.symm
  obtain ⟨σ,hσ⟩ := sur.hasRightInverse
  let J x y := u (σ x) (σ y)
  have d (x y : E) : J (p x) (p y) = u x y :=
    (fixed (f := fun t => u t (σ (p y))) (fun z => fst z _) (hσ (p x))).trans
      (fixed (f := u x) (last x) (hσ (p y)))
  refine ⟨J,?_⟩
  funext a b c
  obtain ⟨x,rfl⟩ := sur a
  obtain ⟨y,rfl⟩ := sur b
  obtain ⟨z,rfl⟩ := sur c
  rw [← eq,← e]
  simp only [associatorCoboundary,← map_mul,d]

omit [RootableBy A ℕ] in
theorem crossing_one {d : E → B → A}
    (v : Laws (fun x y z => β (p x) (p y) (p z)) (fun x y => d x (p y)))
    (n : IsNormalizedAssociator β) (x : E) : d x 1 = 1 := by
  have e := v.hexagon_right x 1 1
  simp only [one_mul,map_one,n.left,n.middle,mul_one] at e
  exact mul_left_cancel (show d x 1 * d x 1 = d x 1 * 1 by rw [← e,mul_one])

/-- Two quotient associators for the same marked quadratic group
differ by a coboundary on the quotient itself. -/
theorem unique [Finite E] (sur : Function.Surjective p) (t : QuotientTwist p q β)
    (u : QuotientTwist p q γ) : AssociatorCohomologous β γ := by
  obtain ⟨d,v,h⟩ := t.crossing
  obtain ⟨d',w,h'⟩ := u.crossing
  let V : cocycles E A := ⟨(_, _),v⟩
  let W : cocycles E A := ⟨(_, _),w⟩
  obtain ⟨j,e⟩ := exists_boundary (V / W) (fun x => div_eq_one.mpr ((h x).trans (h' x).symm))
  have eq (x y z : E) : associatorCoboundary j x y z = (β/γ) (p x) (p y) (p z) :=
    congrArg (fun a : cocycles E A => a.val.1 x y z) e
  have n : IsNormalizedAssociator (β/γ) := by
    constructor <;> intros <;>
      simp [t.normalized.left,t.normalized.middle,t.normalized.right,
        u.normalized.left,u.normalized.middle,u.normalized.right]
  have s (x l : E) (hl : l ∈ p.ker) : j l x = j x l := by
    have b : j l x / j x l = d x (p l) / d' x (p l) :=
      congrArg (fun a : cocycles E A => a.val.2 x l) e
    rw [show p l = 1 from hl,crossing_one v t.normalized,crossing_one w u.normalized,
      div_one,div_eq_one] at b
    exact b
  obtain ⟨J,f⟩ := descend_gauge sur j eq n s
  refine ⟨J,fun x y z => ?_⟩
  rw [f,Pi.div_apply,Pi.div_apply,Pi.div_apply,mul_div_cancel]

end QuotientTwist
end CatLib.AbelianThreeCocycle
