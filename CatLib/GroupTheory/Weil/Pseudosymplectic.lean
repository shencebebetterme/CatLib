/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:52:16 +08:00
-/
module

public import CatLib.GroupTheory.Weil.CentralProduct

/-! # Inner automorphisms and the orthogonal preimage in the Weil representation -/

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

theorem inner (x : B) :
    MulAut.conj x = (autEquiv Y (translation Y x.v)).val := by
  apply MulEquiv.ext
  intro y
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  change x*y = move Y (translation Y x.v) y * x
  refine Heis.ext (mul_comm x.v y.v) (Subtype.ext ?_)
  change x.z.val*y.z.val*J Y x.v y.v =
    y.z.val*phase Y (translation Y x.v) y.v*x.z.val*J Y y.v x.v
  rw [phase_translation,commutator,mul_assoc _ x.z.val, mul_left_comm _ x.z.val,
    mul_assoc y.z.val,div_mul_cancel, mul_assoc]

def outer : (A₀) →* (Sp) := (L).comp (autEquiv Y).symm.toMonoidHom

theorem outer_apply (g : T) : outer Y (autEquiv Y g) = L g := by
  change L ((autEquiv Y).symm (autEquiv Y g)) = _
  rw [MulEquiv.symm_apply_apply]

theorem inner_iff (f : A₀) : f ∈ (outer Y).ker ↔ ∃ x : B, MulAut.conj x = f.val := by
  obtain ⟨g,rfl⟩ := (autEquiv Y).surjective f
  rw [MonoidHom.mem_ker,outer_apply]
  constructor
  · intro h
    refine ⟨sectionV Y (vector Y g),?_⟩
    have e := split Y g
    rw [h,show linear Y 1 = 1 from rfl,mul_one] at e
    rw [inner,show (sectionV Y (vector Y g)).v = vector Y g from rfl,e]
  · rintro ⟨x,h⟩
    rw [inner] at h
    rw [← (autEquiv Y).injective (Subtype.ext h)]
    rfl

def outerEquiv : ((A₀) ⧸ (outer Y).ker) ≃* (Sp) :=
  QuotientGroup.quotientKerEquivOfSurjective (outer Y)
    fun g => ⟨autEquiv Y (linear Y g), outer_apply Y _⟩

def orthogonal : Subgroup (Sp) where
  carrier := {g | ∀ v, J Y (g.val v) (g.val v) = J Y v v}
  one_mem' _ := rfl
  mul_mem' {_ g} h k v := (h (g.val v)).trans (k v)
  inv_mem' {g} h v := by
    have e := h (g.val.symm v)
    rw [MulEquiv.apply_symm_apply] at e
    exact e.symm

def Ps : Subgroup (T) := (orthogonal Y).comap (L)

theorem mem_Ps (g : T) : g ∈ Ps Y ↔ ∀ v, phase Y g v ^ 2 = 1 := by
  change (∀ v, J Y ((L g).val v) ((L g).val v) = J Y v v) ↔ _
  apply forall_congr'
  intro v
  have e := phase_square Y g v
  constructor
  · intro h
    rw [h] at e
    exact mul_right_cancel (e.trans (one_mul _).symm)
  · intro h
    rwa [h,one_mul] at e

theorem stabilizer (g : T) :
    g ∈ Ps Y ↔ ∀ x ∈ binary Y, (autEquiv Y g).val x ∈ binary Y := by
  rw [mem_Ps]
  constructor
  · intro h x hx
    change (x.z.val*phase Y g x.v)^2 = 1
    rw [mul_pow,h,mul_one]
    exact hx
  · intro h v
    have e := h (sectionV Y v) (one_pow _)
    change (1*phase Y g v)^2 = 1 at e
    rwa [one_mul] at e

local notation "k" => ZMod 2

def polar (g : MulAut (V)) (q : (V) → k) : Prop :=
  ∀ x y, q (x*y) - q x - q y = (g y).toAdd.2 (g x).toAdd.1 - y.toAdd.2 x.toAdd.1

theorem sign_injective : Function.Injective sign := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first | rfl | exact False.elim (minus_ne_one (by
    first | exact h | exact h.symm))

omit [FiniteDimensional (ZMod 2) Y] in
theorem polar_iff (g : MulAut (V)) (q : (V) → k) :
    polar Y g q ↔ ∀ x y, sign (q (x*y)) * J Y x y =
      sign (q x) * sign (q y) * J Y (g x) (g y) := by
  unfold polar
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [sub_eq_sub_iff_add_eq_add,sub_add_eq_add_sub,sub_eq_iff_eq_add,← sign_injective.eq_iff,
    sign_add,sign_add,sign_add]
  unfold J
  simp only [mul_assoc,mul_comm]

theorem polar_lift (g : MulAut (V)) (q : (V) → k) (h : polar Y g q) :
    ∃! t : Ps Y, (L t.val).val = g ∧ ∀ x, phase Y t.val x = sign (q x) := by
  have hh := (polar_iff Y g q).mp h
  let r (x : V) : C₄ := ⟨sign (q x), fourth (by
    rw [sq,← sign_add,show q x + q x = 0 from by generalize q x = a; fin_cases a <;> rfl]
    rfl)⟩
  let F : MulAut (B) := {
    toFun := fun x => ⟨g x.v,x.z*r x.v⟩
    invFun := fun x => ⟨g.symm x.v,x.z / r (g.symm x.v)⟩
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    map_mul' := fun x y => by
      refine Heis.ext (map_mul g _ _) (Subtype.ext ?_)
      change x.z.val*y.z.val*J Y x.v y.v*sign (q (x.v*y.v)) =
        x.z.val*sign (q x.v)*(y.z.val*sign (q y.v))*J Y (g x.v) (g y.v)
      rw [mul_assoc,mul_comm (J Y x.v y.v),hh]
      ac_rfl }
  have f : F ∈ aut₀ Y := by
    intro z
    have e : r 1 = 1 := (one_mul (r 1)).symm.trans (congrArg Heis.z (map_one F))
    change Heis.mk (g 1) (z*r 1) = Heis.mk 1 z
    rw [e,mul_one,map_one]
  obtain ⟨t,ht⟩ := (autEquiv Y).surjective ⟨F,f⟩
  have a : (L t).val = g := MulEquiv.ext fun x => congrArg (fun u => base Y u x) ht
  have b (x : V) : phase Y t x = sign (q x) := by
    have eq : (1 : C₄) * fourthPhase Y t x = 1 * r x :=
      congrArg (fun u => weight Y u x) ht
    exact congrArg Subtype.val (mul_left_cancel eq)
  have m : t ∈ Ps Y := by
    apply (mem_Ps Y t).mpr
    intro x
    rw [b,sign]
    split <;> simp
  refine ⟨⟨t,m⟩,⟨a,b⟩,?_⟩
  rintro s ⟨u,w⟩
  apply Subtype.ext
  apply (autEquiv Y).injective
  change autEquiv Y s.val = autEquiv Y t
  rw [ht]
  refine Subtype.ext (MulEquiv.ext fun x => ?_)
  change move Y s.val x = Heis.mk (g x.v) (x.z*r x.v)
  rw [move,u]
  exact Heis.ext rfl (congrArg (x.z * ·) (Subtype.ext (w _)))

def quadratic (t : Ps Y) (x : V) : k := if phase Y t.val x = 1 then 0 else 1

theorem sign_quadratic (t : Ps Y) (x : V) :
    sign (quadratic Y t x) = phase Y t.val x := by
  have h : (phase Y t.val x : ℂ)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val,(mem_Ps Y t.val).mp t.property,Units.val_one]
  unfold quadratic
  rcases sq_eq_one_iff.mp h with a|a
  · rw [ite_eq_left (Units.ext a)]
    exact (Units.ext a).symm
  · have e : phase Y t.val x = -1 := Units.ext a
    rw [ite_eq_right (fun h => minus_ne_one (e.symm.trans h)),e]
    rfl

theorem quadratic_polar (t : Ps Y) : polar Y (L t.val).val (quadratic Y t) := by
  apply (polar_iff Y _ _).mpr
  intro x y
  rw [sign_quadratic,sign_quadratic,sign_quadratic,phase_product]

theorem quadratic_mul (s t : Ps Y) (v : V) :
    quadratic Y (s*t) v = quadratic Y s ((L t.val).val v) + quadratic Y t v := by
  apply sign_injective
  rw [sign_add,sign_quadratic,sign_quadratic,sign_quadratic,Subgroup.coe_mul,phase_mul]

local notation "Z₄" => Multiplicative (ZMod 4)

def twice (a : k) : Z₄ := if a = 0 then 1 else ofAdd 2

theorem quadratic_action (s : Ps Y) (v : V) (z : Z₄) :
    (autEquiv Y s.val).val ⟨v,cyclic z⟩ =
      ⟨(L s.val).val v,cyclic (z * twice (quadratic Y s v))⟩ := by
  change Heis.mk ((L s.val).val v) (cyclic z * fourthPhase Y s.val v) = _
  rw [map_mul]
  refine Heis.ext rfl (congrArg (cyclic z * ·) (Subtype.ext ?_))
  change phase Y s.val v = _
  rw [← sign_quadratic,twice,sign]
  split
  · rw [map_one]; rfl
  · exact cyclic_two.symm

end CatLib.BinarySymplectic.Weil
