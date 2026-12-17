/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:27:30 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianPairing
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Testing (24) of Davydov–Simmons on a split metric extension

The associator and the cochain changing the basis take only sign values.
Reversing the direction of the scalar associator therefore has no effect.
The subgroup multiplication is trivial in this basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovSimmons
open AbelianThreeCocycle
open scoped Classical
set_option maxHeartbeats 1000000

section
variable {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]

def carry (s : H → G) (x y : H) := s x * s y / s (x*y)

/-- The expression printed in (24) for multiplication cochain η = 1. -/
def formula24 (α : G → G → G → A) (c : G → G → A) (s : H → G) (x y z : H) : A :=
  (α (s x) (s y) (s z) * α (carry s x y) (s (x*y)) (s z) *
    c (s (x*y) * s z) (carry s x y)) /
  (α (s x) (s (y*z)) (carry s y z) * c (s (x*y)) (carry s x y))
end

abbrev D := Multiplicative (ZMod 2)
abbrev B := D × D
abbrev E := B × B

def x : B := (Multiplicative.ofAdd 1,1)
def y : B := (1,Multiplicative.ofAdd 1)
def s (a : B) : E := (a,if a = x*y then x else 1)
def p : E →* B := MonoidHom.fst _ _

theorem section_spec (a : B) : p (s a) = a := rfl

theorem section_one : s 1 = 1 := by decide

def dual : B ≃* (B →* ℂˣ) :=
  (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B ℂ).some.symm

def gauge (a b : E) : ℂˣ := if a = (x,1) ∧ b = (1,x) then -1 else 1

def α := associatorCoboundary gauge

def c (a b : E) := dual a.2 b.1 * (gauge b a / gauge a b)

theorem laws : Laws α c := by
  let b : E →* E →* ℂˣ := MonoidHom.mk' (fun a => (dual a.2).comp p)
    (fun a b => MonoidHom.ext fun z => by simp)
  have h := (ofBicharacter b * boundary E ℂˣ gauge).property
  change Laws (1 * α) c at h
  rwa [one_mul] at h

theorem normalized : IsNormalizedAssociator α := by
  have l (a : E) : gauge 1 a = 1 := ite_eq_right (fun h => (by decide : (1 : E) ≠ (x,1)) h.1)
  have r (a : E) : gauge a 1 = 1 := ite_eq_right (fun h => (by decide : (1 : E) ≠ (1,x)) h.2)
  constructor <;> intros <;> simp [α,associatorCoboundary,l,r]

theorem sign (a b d : E) : α a b d = (α a b d)⁻¹ := by
  have sq (u v : E) : gauge u v * gauge u v = 1 := by unfold gauge; split <;> simp
  apply eq_inv_of_mul_eq_one_left
  simp only [α,associatorCoboundary,div_mul_div_comm,mul_mul_mul_comm (gauge _ _) _ (gauge _ _) _,sq,mul_one,div_one]

theorem crossing_units (a : E) : c a 1 = 1 ∧ c 1 a = 1 := by
  have l (b : E) : gauge 1 b = 1 := ite_eq_right (fun h => (by decide : (1 : E) ≠ (x,1)) h.1)
  have r (b : E) : gauge b 1 = 1 := ite_eq_right (fun h => (by decide : (1 : E) ≠ (1,x)) h.2)
  simp [c,l,r]

/-- Both equations printed immediately after (8) hold as well. -/
theorem printed_hexagons (a b d : E) :
    c a d * c b d * α a d b = c (a*b) d * α a b d * α d a b ∧
    c a d * c a b * α a b d = c a (b*d) * α b a d * α b d a := by
  constructor
  · have h := laws.hexagon_left a b d
    simp only [← sign] at h
    exact (show _ = c a d * α a d b * c b d by ac_rfl).trans
      (h.symm.trans (by ac_rfl))
  · have h := laws.hexagon_right a b d
    have sq (u v w : E) : α u v w * α u v w = 1 := by
      exact (eq_inv_iff_mul_eq_one.mp (sign u v w))
    apply mul_right_cancel (b := α b a d * α a b d)
    calc
      _ = c a d * α b a d * c a b * (α a b d * α a b d) := by ac_rfl
      _ = α b d a * c a (b*d) * α a b d * (α b a d * α b a d) := by rw [sq,sq,h]
      _ = _ := by ac_rfl

theorem trivial_on_kernel (a b d : E) (ha : a ∈ p.ker) (hb : b ∈ p.ker) :
    α a b d = 1 ∧ c a b = 1 := by
  have g (u v : E) (hu : u ∈ p.ker) : gauge u v = 1 := by
    apply ite_eq_right
    rintro ⟨rfl,_⟩
    exact (by decide : x ≠ 1) hu
  simp only [α,associatorCoboundary,c,g a _ ha,g b _ hb,g _ _ (p.ker.mul_mem ha hb),
    show b.1 = 1 from hb,map_one,mul_one,div_one,and_self]

theorem diag (a : E) : c a a = dual a.2 a.1 := by simp [c]

theorem polar (a b : E) :
    polarization (fun z => c z z) a b = dual a.2 b.1 * dual b.2 a.1 := by
  simp only [polarization,diag,Prod.fst_mul,Prod.snd_mul,map_mul,MonoidHom.mul_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul]
  abel

def exampleExtension : LagrangianExtension ℂ B where
  E := E
  form := laws.preMetricForm
  metric := by
    intro a h
    change ∀ b, polarization (fun z => c z z) a b = 1 at h
    simp only [polar] at h
    apply Prod.ext
    · apply (CommGroup.forall_apply_eq_apply_iff B (M := ℂ)).mp
      intro χ
      obtain ⟨b,rfl⟩ := dual.surjective χ
      simpa using h (1,b)
    · apply dual.injective
      apply MonoidHom.ext
      intro b
      simpa using h (b,1)
  p := p
  surjective := fun a => ⟨s a,rfl⟩
  isotropic l hl := (trivial_on_kernel l l l hl hl).2
  size := by rw [Nat.card_prod,pow_two]

def candidate := formula24 α c s

theorem pentagon_values :
    candidate (x*x) y y = 1 ∧ candidate x x (y*y) = 1 ∧ candidate x x y = 1 ∧
    candidate x (x*y) y = -1 ∧ candidate x y y = 1 := by
  have cross (a b d : B) : c (s a) (carry s b d) =
      gauge (carry s b d) (s a) / gauge (s a) (carry s b d) := by
    simp [c,carry,s]
  have cross' (a b d e : B) : c (s a * s e) (carry s b d) =
      gauge (carry s b d) (s a * s e) / gauge (s a * s e) (carry s b d) := by
    simp [c,carry,s]
  simp only [candidate,formula24,cross,cross',α,associatorCoboundary,gauge]
  simp +decide

theorem not_cocycle : ¬ IsAssociatorCocycle candidate := by
  intro h
  obtain ⟨a,b,d,e,f⟩ := pentagon_values
  have t := h x x y y
  rw [a,b,d,e,f,mul_one,one_mul,mul_one] at t
  have u := congrArg Units.val t
  norm_num at u

end CatLib.DavydovSimmons
