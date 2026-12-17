/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:16:50 +08:00
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.ZMod.QuotientGroup

/-! # Small spherical triangle actions

Start at a point fixed by the rotation of order m. The involution
and the rotation preserve a set of at most 4, 6 or 12 points for
m = 3, 4 or 5. One local rule, obtained from the relation of order
three, determines all the incidences.
-/

@[expose] public section
namespace CatLib.Frobenius.SphericalTriangle
open scoped Classical Pointwise
set_option maxHeartbeats 750000

variable {G D : Type*} [Group G] [MulAction G D] {x z : G}

def SmallOrbit (x z : G) (o : D) : Prop :=
  ∃ S : Set D, S.Finite ∧ o ∈ S ∧ ∀ u ∈ S, x • u ∈ S ∧ z • u ∈ S

private theorem back (hx : x^2 = 1) {u v : D} (h : x • u = v) : x • v = u := by
  rw [← h,← mul_smul,← sq,hx,one_smul]

private theorem rule (hx : x^2 = 1) (ht : (x*z)^3 = 1)
    {u v w : D} (a : z • u = v) (b : x • v = w) :
    z • x • z • w = x • u := by
  have eq : z * x * z * x * z = x := by
    calc
      _ = x * (x*z)^3 := by rw [pow_succ,pow_two,← mul_assoc,← mul_assoc,← mul_assoc,
        ← mul_assoc,← mul_assoc x x,← sq,hx,one_mul]
      _ = x := by rw [ht,mul_one]
  rw [← b,← a,← mul_smul,← mul_smul,← mul_smul,← mul_smul,eq]

theorem tetrahedron (hx : x^2 = 1) (ht : (x*z)^3 = 1) (hz : z^3 = 1)
    {o : D} (ho : z • o = o) : SmallOrbit x z o := by
  let a := x • o
  let b := z • a
  let c := z • b
  have za : z • a = b := rfl
  have zb : z • b = c := rfl
  have zc : z • c = a := by
    change z • z • z • a = a
    rw [← mul_smul,← mul_smul,← sq,← pow_succ,hz,one_smul]
  have xo : x • o = a := rfl
  have xa := back hx xo
  have xb : x • b = c := MulAction.injective z
    ((rule hx ht ho xo).trans zc.symm)
  have xc := back hx xb
  refine ⟨{o,a,b,c},by simp,by simp,?_⟩
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl|rfl|rfl|rfl <;> grind

theorem octahedron (hx : x^2 = 1) (ht : (x*z)^3 = 1) (hz : z^4 = 1)
    {o : D} (ho : z • o = o) : SmallOrbit x z o := by
  let a := x • o
  let b := z • a
  let c := z • b
  let d := z • c
  let e := x • c
  have za : z • a = b := rfl
  have zb : z • b = c := rfl
  have zc : z • c = d := rfl
  have zd : z • d = a := by
    change z • z • z • z • a = a
    rw [← mul_smul,← mul_smul,← mul_smul,← sq,← pow_succ,← pow_succ,hz,one_smul]
  have xo : x • o = a := rfl
  have xa := back hx xo
  have xb : x • b = d := MulAction.injective z ((rule hx ht ho xo).trans zd.symm)
  have xd := back hx xb
  have xc : x • c = e := rfl
  have xe := back hx xc
  have ze : z • e = e := rule hx ht zc xd
  refine ⟨{o,a,b,c,d,e},by simp,by simp,?_⟩
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> grind

theorem icosahedron (hx : x^2 = 1) (ht : (x*z)^3 = 1) (hz : z^5 = 1)
    {o : D} (ho : z • o = o) : SmallOrbit x z o := by
  let a := x • o
  let b := z • a
  let c := z • b
  let d := z • c
  let e := z • d
  let f := x • c
  let g := z • f
  let h := z • g
  let i := z • h
  let j := z • i
  let k := x • i
  have cy (u : D) : z • z • z • z • z • u = u := by
    rw [← mul_smul,← mul_smul,← mul_smul,← mul_smul,← sq,← pow_succ,← pow_succ,
      ← pow_succ,hz,one_smul]
  have za : z • a = b := rfl
  have zb : z • b = c := rfl
  have zc : z • c = d := rfl
  have zd : z • d = e := rfl
  have ze : z • e = a := cy a
  have zf : z • f = g := rfl
  have zg : z • g = h := rfl
  have zh : z • h = i := rfl
  have zi : z • i = j := rfl
  have zj : z • j = f := cy f
  have xo : x • o = a := rfl
  have xa := back hx xo
  have xb : x • b = e := MulAction.injective z ((rule hx ht ho xo).trans ze.symm)
  have xe := back hx xb
  have xc : x • c = f := rfl
  have xf := back hx xc
  have xd : x • d = g := (rule hx ht zd xe).symm
  have xg := back hx xd
  have xh : x • h = j := MulAction.injective z ((rule hx ht zc xd).trans zj.symm)
  have xj := back hx xh
  have xi : x • i = k := rfl
  have xk := back hx xi
  have zk : z • k = k := rule hx ht zi xj
  refine ⟨{o,a,b,c,d,e,f,g,h,i,j,k},by simp,by simp,?_⟩
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind

theorem dihedral (hx : x^2 = 1) (ht : (x*z)^2 = 1) {o : D} (ho : z • o = o) :
    SmallOrbit x z o := by
  have rel : z * x * z = x := by
    calc
      _ = x * (x*z)^2 := by simp only [sq,← mul_assoc,show x*x = 1 by rw [← sq,hx],one_mul]
      _ = x := by rw [ht,mul_one]
  have fix : z • x • o = x • o := by
    calc
      _ = (z*x*z) • o := by rw [mul_smul,ho,mul_smul]
      _ = _ := by rw [rel]
  let a := x • o
  have xo : x • o = a := rfl
  have xa := back hx xo
  have za : z • a = a := fix
  refine ⟨{o,a},by simp,by simp,?_⟩
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu ⊢
  grind

/-- Either the dihedral case or one of the three polyhedral cases. -/
def Relations (x z : G) : Prop :=
  x^2 = 1 ∧ IsOfFinOrder z ∧
    ((x*z)^2 = 1 ∨ (x*z)^3 = 1 ∧ (z^3 = 1 ∨ z^4 = 1 ∨ z^5 = 1))

theorem orbit (h : Relations x z) {o : D} (ho : z • o = o) : SmallOrbit x z o := by
  rcases h with ⟨a,_,b|⟨b,c|c|c⟩⟩
  · exact dihedral a b ho
  · exact tetrahedron a b c ho
  · exact octahedron a b c ho
  exact icosahedron a b c ho

private theorem finite_of_orbit (gen : ∀ H : Subgroup G, x ∈ H → z ∈ H → ⊤ ≤ H)
    (hz : IsOfFinOrder z)
    (small : ∀ o : G ⧸ Subgroup.zpowers z, z • o = o → SmallOrbit x z o) : Finite G := by
  let H := Subgroup.zpowers z
  let o : G ⧸ H := (1 : G)
  have ho : z • o = o := by
    change ((z * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one,eq_comm]
    apply QuotientGroup.eq.mpr
    rw [inv_one,one_mul]
    exact Subgroup.mem_zpowers _
  obtain ⟨S,fin,mem,closed⟩ := small o ho
  have top : ⊤ ≤ MulAction.stabilizer G S := by
    apply gen
    · rw [MulAction.mem_stabilizer_set_iff_smul_set_subset fin]
      rintro _ ⟨u,hu,rfl⟩
      exact (closed u hu).1
    rw [MulAction.mem_stabilizer_set_iff_smul_set_subset fin]
    rintro _ ⟨u,hu,rfl⟩
    exact (closed u hu).2
  have all : S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
    have sub := (MulAction.mem_stabilizer_set_iff_smul_set_subset fin).mp
      (top (Subgroup.mem_top g))
    have t : g • o ∈ S := sub ⟨o,mem,rfl⟩
    change ((g * 1 : G) : G ⧸ H) ∈ S at t
    rwa [mul_one] at t
  rw [all] at fin
  let : Finite (G ⧸ H) := Set.finite_univ_iff.mp fin
  exact (Subgroup.finite_iff_finite_and_finiteIndex H).mpr
    ⟨hz.finite_zpowers,Subgroup.finiteIndex_of_finite_quotient⟩

theorem finite (gen : ∀ H : Subgroup G, x ∈ H → z ∈ H → ⊤ ≤ H)
    (h : Relations x z) : Finite G :=
  finite_of_orbit gen h.2.1 fun _ => orbit h

theorem finite_commuting (gen : ∀ H : Subgroup G, x ∈ H → z ∈ H → ⊤ ≤ H)
    (hx : IsOfFinOrder x) (hz : IsOfFinOrder z) (e : Commute x z) : Finite G := by
  apply finite_of_orbit gen hz
  intro o ho
  let S := Subgroup.zpowers x
  let : Finite S := hx.finite_zpowers
  refine ⟨Set.range (fun g : S => g.val • o),Set.finite_range _,⟨1,one_smul _ _⟩,?_⟩
  rintro _ ⟨g,rfl⟩
  refine ⟨⟨⟨x*g.val,S.mul_mem (Subgroup.mem_zpowers _) g.property⟩,mul_smul _ _ _⟩,g,?_⟩
  have c : Commute z g.val := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    rw [← hn]
    exact e.symm.zpow_right n
  rw [← mul_smul,c.eq,mul_smul,ho]

variable {y : G}

/-- A commuting pair or any ordering of the three peripheral classes
with a spherical triangle presentation. -/
def Small (x y : G) : Prop :=
  Commute x y ∨ Relations x y ∨ Relations y x ∨ Relations x (x*y) ∨
    Relations y (y*x) ∨ Relations (x*y) y⁻¹ ∨ Relations (y*x) x⁻¹

theorem finite_small (gen : ∀ H : Subgroup G, x ∈ H → y ∈ H → ⊤ ≤ H)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (s : Small x y) : Finite G := by
  rcases s with h|h|h|h|h|h|h
  · exact finite_commuting gen hx hy h
  · exact finite gen h
  · exact finite (fun H a b => gen H b a) h
  · refine finite (fun H a b => gen H a ?_) h
    simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem a) b
  · refine finite (fun H a b => gen H ?_ a) h
    simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem a) b
  · refine finite (fun H a b => gen H ?_ (H.inv_mem_iff.mp b)) h
    simpa only [mul_inv_cancel_right] using H.mul_mem a b
  · refine finite (fun H a b => gen H (H.inv_mem_iff.mp b) ?_) h
    simpa only [mul_inv_cancel_right] using H.mul_mem a b

end CatLib.Frobenius.SphericalTriangle
