/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:47:54 +08:00
-/
module

public import CatLib.GroupTheory.Weil.Intertwiners

/-! # The Heisenberg group enlarged by fourth roots of unity -/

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

theorem J_sq (x y : V) : J Y x y ^ 2 = 1 := by
  rw [sq, ← J_mul, (p).square]
  simp [J,sign]

theorem fourth {a : ℂˣ} (h : a^2 = 1) : a ∈ rootsOfUnity 4 ℂ := by
  rw [mem_rootsOfUnity, show 4 = 2*2 by decide, pow_mul,h,one_pow]

def j4 (x y : V) : C₄ := ⟨J Y x y, fourth (J_sq Y x y)⟩

@[ext] structure Heis where
  v : V
  z : C₄

local notation "B" => Heis Y

instance : Mul (B) := ⟨fun x y => ⟨x.v*y.v,x.z*y.z*j4 Y x.v y.v⟩⟩
instance : One (B) := ⟨⟨1,1⟩⟩
instance : Inv (B) := ⟨fun x => ⟨x.v⁻¹,(x.z * j4 Y x.v⁻¹ x.v)⁻¹⟩⟩

theorem j4_one (x : V) : j4 Y x 1 = 1 := by
  apply Subtype.ext
  change J Y x 1 = 1
  simp [J,sign]

theorem one_j4 (x : V) : j4 Y 1 x = 1 := by
  apply Subtype.ext
  change J Y 1 x = 1
  simp [J,sign]

instance : Group (B) := Group.ofLeftAxioms
  (fun a b c => by
    apply Heis.ext
    · exact mul_assoc _ _ _
    apply Subtype.ext
    change a.z.val * b.z.val * J Y a.v b.v * c.z.val * J Y (a.v*b.v) c.v =
      a.z.val * (b.z.val * c.z.val * J Y b.v c.v) * J Y a.v (b.v*c.v)
    rw [J_mul,mul_J]
    ac_rfl)
  (fun a => Heis.ext (one_mul _) (by
    change 1 * a.z * j4 Y 1 a.v = a.z
    rw [one_j4,mul_one,one_mul]))
  (fun a => Heis.ext (inv_mul_cancel _) (by
    change (a.z * j4 Y a.v⁻¹ a.v)⁻¹ * a.z * j4 Y a.v⁻¹ a.v = 1
    rw [mul_assoc,inv_mul_cancel]))

def central : (C₄) →* (B) :=
  MonoidHom.mk' (fun z => ⟨1,z⟩) fun z w =>
    Heis.ext (one_mul _).symm (by change z*w = z*w*j4 Y 1 1; rw [one_j4,mul_one])

def sectionV (v : V) : B := ⟨v,1⟩

theorem central_mul (z : C₄) (x : B) :
    central Y z * x = ⟨x.v,z*x.z⟩ :=
  Heis.ext (one_mul _) (by change z*x.z*j4 Y 1 x.v = _; rw [one_j4,mul_one])

theorem decompose (x : B) : central Y x.z * sectionV Y x.v = x := by
  rw [central_mul]
  exact Heis.ext rfl (mul_one _)

theorem sectionV_mul (v w : V) :
    sectionV Y v * sectionV Y w = central Y (j4 Y v w) * sectionV Y (v*w) := by
  rw [central_mul]
  refine Heis.ext rfl ?_
  change 1*1*j4 Y v w = j4 Y v w*1
  simp

theorem center_iff (x : B) : x ∈ Subgroup.center (B) ↔ x.v = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    by_contra n
    obtain ⟨v,hv⟩ := (p).partner n
    apply hv
    rw [commutator,div_eq_one]
    have e := congrArg Heis.z (h (sectionV Y v))
    change 1*x.z*j4 Y v x.v = x.z*1*j4 Y x.v v at e
    rw [one_mul,mul_one] at e
    exact congrArg Subtype.val (mul_left_cancel e.symm)
  · intro h y
    apply Heis.ext
    · exact mul_comm _ _
    change y.z * x.z * j4 Y y.v x.v = x.z * y.z * j4 Y x.v y.v
    rw [h,one_j4,j4_one,mul_comm y.z]

def aut₀ : Subgroup (MulAut (B)) where
  carrier := {f | ∀ z, f (central Y z) = central Y z}
  one_mem' _ := rfl
  mul_mem' {f _g} hf hg z := (congrArg f (hg z)).trans (hf z)
  inv_mem' {f} hf z := f.symm_apply_eq.mpr (hf z).symm

local notation "A₀" => aut₀ Y

def base (f : A₀) (v : V) := (f.val (sectionV Y v)).v
def weight (f : A₀) (v : V) := (f.val (sectionV Y v)).z

theorem auto_apply (f : A₀) (x : B) :
    f.val x = ⟨base Y f x.v,x.z*weight Y f x.v⟩ := by
  conv_lhs => rw [← decompose Y x,map_mul,f.property,central_mul]
  rfl

theorem base_mul (f : A₀) (x y : V) : base Y f (x*y) = base Y f x * base Y f y := by
  have e := map_mul f.val (sectionV Y x) (sectionV Y y)
  rw [sectionV_mul,map_mul,f.property,central_mul] at e
  exact congrArg Heis.v e

theorem weight_product (f : A₀) (x y : V) :
    J Y x y * (weight Y f (x*y)).val =
      (weight Y f x).val * (weight Y f y).val * J Y (base Y f x) (base Y f y) := by
  have e := map_mul f.val (sectionV Y x) (sectionV Y y)
  rw [sectionV_mul,map_mul,f.property,central_mul] at e
  exact congrArg (fun b => b.z.val) e

theorem base_comp (f g : A₀) (v : V) : base Y (f*g) v = base Y f (base Y g v) :=
  by exact (congrArg Heis.v (auto_apply Y f (g.val (sectionV Y v))) : _ = (⟨_,_⟩ : B).v)

def induced (f : A₀) : Sp :=
  ⟨{ toFun := base Y f
     invFun := base Y f⁻¹
     left_inv := fun v => by rw [← base_comp,inv_mul_cancel]; rfl
     right_inv := fun v => by rw [← base_comp,mul_inv_cancel]; rfl
     map_mul' := base_mul Y f }, by
    intro v w
    change (p).form (base Y f v) (base Y f w) = _
    rw [commutator,commutator]
    have h := weight_product Y f v w
    have k := weight_product Y f w v
    rw [mul_comm w v,mul_comm (weight Y f w).val] at k
    rw [div_eq_div_iff_mul_eq_mul]
    apply mul_left_cancel (a := (weight Y f v).val * (weight Y f w).val)
    rw [← mul_assoc,← h,mul_left_comm _ (J Y v w),← k]
    ac_rfl⟩

theorem phase_square (g : T) (v : V) :
    (phase Y g v)^2 * J Y ((L g).val v) ((L g).val v) = J Y v v := by
  have h := phase_product Y g v v
  rw [(p).square,phase_unit,one_mul] at h
  rw [sq,h]

def fourthPhase (g : T) (v : V) : C₄ :=
  ⟨phase Y g v, by
    have h := congrArg (fun a : ℂˣ => a^2) (phase_square Y g v)
    rw [mul_pow,J_sq,J_sq,mul_one] at h
    rw [mem_rootsOfUnity,show 4 = 2*2 by decide,pow_mul,h]⟩

def move (g : T) (x : B) : B := ⟨(L g).val x.v,x.z*fourthPhase Y g x.v⟩

theorem move_one (x : B) : move Y 1 x = x := by
  unfold move
  rw [map_one,show fourthPhase Y 1 x.v = 1 from Subtype.ext (phase_one Y x.v),mul_one]
  rfl

theorem move_mul (g h : T) (x : B) : move Y (g*h) x = move Y g (move Y h x) := by
  unfold move
  rw [map_mul]
  refine Heis.ext rfl (Subtype.ext ?_)
  change x.z.val * phase Y (g*h) x.v =
    x.z.val * phase Y h x.v * phase Y g ((L h).val x.v)
  rw [phase_mul,mul_assoc,mul_comm (phase Y h _)]

theorem move_product (g : T) (x y : B) : move Y g (x*y) = move Y g x * move Y g y := by
  refine Heis.ext (map_mul (L g).val _ _) (Subtype.ext ?_)
  change x.z.val*y.z.val*J Y x.v y.v*phase Y g (x.v*y.v) =
    x.z.val*phase Y g x.v*(y.z.val*phase Y g y.v)*J Y ((L g).val x.v) ((L g).val y.v)
  rw [mul_assoc,mul_comm (J Y x.v y.v),phase_product]
  ac_rfl

def realize : (T) →* (A₀) :=
  MonoidHom.mk' (fun g => ⟨{
    toFun := move Y g
    invFun := move Y g⁻¹
    left_inv := fun x => by rw [← move_mul,inv_mul_cancel,move_one]
    right_inv := fun x => by rw [← move_mul,mul_inv_cancel,move_one]
    map_mul' := move_product Y g }, fun z => by
      change move Y g ⟨1,z⟩ = ⟨1,z⟩
      simp [move,show fourthPhase Y g 1 = 1 from Subtype.ext (phase_unit Y g)]⟩)
    fun g h => Subtype.ext (MulEquiv.ext (move_mul Y g h))

theorem realize_injective : Function.Injective (realize Y) := by
  intro g h e
  have b : L g = L h := Subtype.ext (MulEquiv.ext fun v =>
    congrArg (fun f => base Y f v) e)
  have w (v : V) : phase Y g v = phase Y h v := by
    have q : (1 : C₄) * fourthPhase Y g v = 1 * fourthPhase Y h v :=
      congrArg (fun f => weight Y f v) e
    exact congrArg Subtype.val (mul_left_cancel q)
  have eq : vector Y g = vector Y h := by
    apply (p).form.injective
    apply MonoidHom.ext
    intro x
    obtain ⟨v,rfl⟩ := (L h).val.surjective x
    have q := w v
    rw [phase,phase,b] at q
    rw [(p).sym, (p).sym (vector Y h)]
    exact mul_left_cancel q
  exact (split Y g).symm.trans (by rw [eq,b,split])

theorem phase_translation (v w : V) :
    phase Y (translation Y v) w = (p).form v w := by
  rw [phase, show L (translation Y v) = 1 from rfl,map_one,Datum.System.unit,one_mul,
    (p).sym v w]
  rfl

theorem translation_of_base_one (f : A₀) (h : ∀ v, base Y f v = v) :
    ∃ v, realize Y (translation Y v) = f := by
  let χ : (V) →* ℂˣ := MonoidHom.mk' (fun v => (weight Y f v).val) fun v w => by
    have e := weight_product Y f v w
    rw [h,h,mul_comm (J Y v w)] at e
    exact mul_right_cancel e
  obtain ⟨v, hv⟩ := (p).form.surjective χ
  refine ⟨v,Subtype.ext (MulEquiv.ext fun x => ?_)⟩
  rw [auto_apply Y f,h]
  change move Y (translation Y v) x = _
  refine Heis.ext rfl (congrArg (x.z * ·) (Subtype.ext ?_))
  change phase Y (translation Y v) x.v = _
  rw [phase_translation,hv]
  rfl

theorem realize_surjective : Function.Surjective (realize Y) := by
  intro f
  let a := linear Y (induced Y f)
  have b (v : V) : base Y (realize Y a) v = base Y f v := rfl
  have t (v : V) : base Y ((realize Y a)⁻¹*f) v = v := by
    rw [base_comp,← b,← base_comp,inv_mul_cancel]
    rfl
  obtain ⟨v,hv⟩ := translation_of_base_one Y _ t
  exact ⟨a * translation Y v, by rw [map_mul,hv,mul_inv_cancel_left]⟩

/-- Proposition 6.3, the group identification. -/
def autEquiv : (T) ≃* (A₀) :=
  MulEquiv.ofBijective (realize Y) ⟨realize_injective Y,realize_surjective Y⟩

def representation : (B) →* (E) where
  toFun x := (x.z.val : ℂ) • rho Y x.v
  map_one' := by change (1 : ℂ) • rho Y 1 = 1; rw [rho_one,one_smul]
  map_mul' x y := by
    change ((x.z.val*y.z.val*J Y x.v y.v : ℂˣ) : ℂ) • rho Y (x.v*y.v) = _
    rw [smul_mul_assoc,mul_smul_comm,rho_mul,smul_smul,smul_smul,
      Units.val_mul,Units.val_mul,mul_assoc]

theorem weil_comparison (g : T) (x : B) :
    (lift Y g).conjAlgEquiv ℂ (representation Y x) =
      representation Y ((autEquiv Y g).val x) := by
  change (lift Y g).conjAlgEquiv ℂ ((x.z.val : ℂ) • rho Y x.v) =
    ((x.z.val*phase Y g x.v : ℂˣ) : ℂ) • rho Y ((L g).val x.v)
  rw [map_smul,lift_rho,smul_smul,Units.val_mul]

end CatLib.BinarySymplectic.Weil
