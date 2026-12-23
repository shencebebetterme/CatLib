/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:54:15 +08:00
-/
module

public import CatLib.GroupTheory.Weil.Pseudosymplectic

/-! # Commuting transvections obstruct a splitting over the orthogonal group -/

@[expose] public section
noncomputable section
namespace CatLib.BinarySymplectic.Weil
open Multiplicative Module Isocategorical SemidirectProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y]
local notation "V" => Space Y
local notation "H" => Y → ℂ
local notation "E" => Module.End ℂ (H)

variable [FiniteDimensional (ZMod 2) Y]
local notation "p" => hyperbolic Y
local notation "Sp" => BinarySymplectic.symplectic (hyperbolic Y)
local notation "D" => BinarySymplectic.datum (hyperbolic Y)
local notation "X" => BinarySymplectic.character (hyperbolic Y)
local notation "Q" => BinarySymplectic.linearPart (hyperbolic Y)

local notation "S" => system Y
local notation "T" => APs Y
local notation "L" => BinarySymplectic.projection (hyperbolic Y) (system Y)

local notation "C₄" => rootsOfUnity 4 ℂ
local notation "B" => Heis Y
local notation "A₀" => aut₀ Y
local notation "O" => orthogonal Y
local notation "τ" => BinarySymplectic.transvection (hyperbolic Y)
local notation "k" => ZMod 2

theorem diagonal_product (x y : V) :
    J Y (x*y) (x*y) = J Y x x * J Y y y * (p).form x y := by
  have i : (J Y y x)⁻¹ = J Y y x :=
    (inv_eq_of_mul_eq_one_right (by rw [← sq,J_sq]))
  rw [J_mul,mul_J,mul_J,commutator,div_eq_mul_inv,i]
  ac_rfl

def reflection (v : V) (h : J Y v v = -1) : O :=
  ⟨τ v, by
    intro x
    change J Y ((p).shear v x) ((p).shear v x) = _
    unfold shear
    split
    · rfl
    · rename_i e
      rw [diagonal_product,(p).sym,((p).signs v x).resolve_left e,h]
      simp⟩

section Obstruction
variable (s : (orthogonal Y) →* APs Y)
    (hs : ∀ g, (hyperbolic Y).projection (system Y) (s g) = g.val)
include hs

theorem fixed_phase (v : V) (h : J Y v v = -1) {x y : V}
    (a : (p).form v x = 1) (b : (p).form v y = 1) :
    phase Y (s (reflection Y v h)) (x*y) =
      phase Y (s (reflection Y v h)) x * phase Y (s (reflection Y v h)) y := by
  have e := phase_product Y (s (reflection Y v h)) x y
  rw [hs,show (reflection Y v h).val.val x = x from ite_eq_left a,
    show (reflection Y v h).val.val y = y from ite_eq_left b] at e
  exact mul_right_cancel e

omit hs [FiniteDimensional (ZMod 2) Y] in
theorem anisotropic_ne {v : V} (h : J Y v v = -1) : v ≠ 1 := by
  rintro rfl
  exact minus_ne_one (h.symm.trans rfl)

theorem axis_phase (v : V) (h : J Y v v = -1) :
    phase Y (s (reflection Y v h)) v ≠ 1 := by
  obtain ⟨x,hx⟩ := (p).partner (anisotropic_ne Y h)
  let r := reflection Y v h
  let y := r.val.val x
  have e : y = x*v := ite_eq_right hx
  have d : r.val.val y = x := (p).shear_square v x
  have a : x*y = v := by rw [e,← mul_assoc,(p).square,one_mul]
  have u := phase_mul Y (s r) (s r) x
  rw [← map_mul,show r*r = 1 from Subtype.ext ((p).transvection_sq v),map_one,phase_one,hs] at u
  have b := phase_product Y (s r) x y
  rw [hs,d,a,mul_comm (phase Y (s r) x),← u,one_mul] at b
  intro n
  rw [show phase Y (s r) v = 1 from n,one_mul] at b
  apply hx
  rw [(p).sym,← one_mul ((p).form x v),← (p).diag x,← map_mul,e.symm,commutator,(p).diag,div_eq_one]
  exact b

theorem perpendicular_phase (v w : V) (h : J Y v v = -1) (k' : J Y w w = -1)
    (ne : w ≠ v) (a : (p).form v w = 1) :
    phase Y (s (reflection Y v h)) w = 1 := by
  obtain ⟨x,hx,n⟩ := (p).separate (anisotropic_ne Y k') ne
  let r := reflection Y v h
  let t := reflection Y w k'
  have c : r*t = t*r := Subtype.ext ((p).commute a)
  have e := congrArg (fun g => phase Y (s g) x) c
  rw [map_mul,map_mul,phase_mul,phase_mul,hs,hs,
    show r.val.val x = x from ite_eq_left hx,show t.val.val x = x*w from ite_eq_right n,
    fixed_phase Y s hs v h hx a,mul_comm (phase Y (s t) x)] at e
  exact mul_left_cancel ((mul_right_cancel e).trans (mul_one _).symm)

end Obstruction

theorem obstruction (a b c : V) (ha : J Y a a = -1) (hb : J Y b b = -1)
    (hc : J Y c c = -1) (ab : (p).form a b = 1) (ac : (p).form a c = 1)
    (bc : (p).form b c = 1) (u : b ≠ a) (v : c ≠ a) (w : c ≠ b)
    (s : (O) →* (T)) (hs : ∀ g, L (s g) = g.val) : False := by
  have e : (p).form a (b*c) = 1 := by rw [map_mul,ab,ac,one_mul]
  have hd : J Y (a*(b*c)) (a*(b*c)) = -1 := by
    rw [diagonal_product,diagonal_product,ha,hb,hc,e,bc]
    simp
  have ne : a*(b*c) ≠ a := fun eq =>
    w (mul_left_cancel ((mul_left_cancel (eq.trans (mul_one a).symm)).trans ((p).square b).symm))
  have z := perpendicular_phase Y s hs a _ ha hd ne (by rw [map_mul,(p).diag,e,mul_one])
  rw [fixed_phase Y s hs a ha ((p).diag a) e,fixed_phase Y s hs a ha ab ac,
    perpendicular_phase Y s hs a b ha hb u ab,perpendicular_phase Y s hs a c ha hc v ac,
    one_mul,mul_one] at z
  exact axis_phase Y s hs a ha z

local notation "I" => Fin (finrank (ZMod 2) Y)
local notation "bY" => Module.finBasis (ZMod 2) Y

def diagonal (i : I) : V := ofAdd ((bY) i,(bY).coord i)

theorem diagonal_J (i j : I) :
    J Y (diagonal Y i) (diagonal Y j) = if i = j then -1 else 1 := by
  change sign ((bY).coord j ((bY) i)) = _
  by_cases e : i = j
  · subst j
    simp [sign]
  · simp [sign,e,Ne.symm e]

theorem diagonal_pair (i j : I) :
    (p).form (diagonal Y i) (diagonal Y j) = 1 := by
  simp only [commutator,diagonal_J,eq_comm (a := j) (b := i),div_self']

theorem diagonal_ne {i j : I} (n : i ≠ j) : diagonal Y i ≠ diagonal Y j := fun e =>
  n ((bY).injective (congrArg (fun x : V => x.toAdd.1) e))

/-- Etingof–Gelaki Remark 6.4. No lift of the orthogonal inclusion for dim Y ≥ 3. -/
theorem orthogonal_nonsplit (big : 3 ≤ finrank k Y) (s : (O) →* (T)) :
    ¬ ∀ g, L (s g) = g.val := by
  let i : I := ⟨0,by omega⟩
  let j : I := ⟨1,by omega⟩
  let l : I := ⟨2,by omega⟩
  intro hs
  apply obstruction Y (diagonal Y i) (diagonal Y j) (diagonal Y l) _ _ _
    (diagonal_pair Y _ _) (diagonal_pair Y _ _) (diagonal_pair Y _ _) _ _ _ s hs
  all_goals first | exact diagonal_ne Y (by simp [i,j,l]) | simp [diagonal_J]

def restrictProjection : (Ps Y) →* (O) := MonoidHom.mk'
  (fun g => ⟨L g.val,g.property⟩) fun g h => Subtype.ext (map_mul (L) g.val h.val)

theorem restrict_onto : Function.Surjective (restrictProjection Y) :=
  fun g => ⟨⟨linear Y g.val,g.property⟩,rfl⟩

def includeVector : (V) →* (Ps Y) := (translation Y).codRestrict (Ps Y) fun _ =>
  (orthogonal Y).one_mem

theorem includeVector_injective : Function.Injective (includeVector Y) :=
  fun _ _ e => congrArg (fun t : Ps Y => vector Y t.val) e

theorem restrict_exact : (includeVector Y).range = (restrictProjection Y).ker := by
  ext g
  rw [MonoidHom.mem_range,MonoidHom.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    rfl
  · intro e
    have m : L g.val = 1 := congrArg Subtype.val e
    have h := split Y g.val
    rw [m, show linear Y 1 = 1 from rfl,mul_one] at h
    exact ⟨vector Y g.val,Subtype.ext h⟩

theorem ps_nonsplit (big : 3 ≤ finrank k Y) (s : (O) →* (Ps Y)) :
    ¬ Function.RightInverse s (restrictProjection Y) := fun h =>
  orthogonal_nonsplit Y big ((Ps Y).subtype.comp s) fun g => congrArg Subtype.val (h g)

end CatLib.BinarySymplectic.Weil
