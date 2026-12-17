/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:35:09 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InductionBoundary

/-! # Corollary 5.6 on the hyperbolic plane of order four

The identity and the coordinate swap both satisfy the three listed
conditions for the diagonal subgroup. Remark 5.7 distinguishes them.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovNikshych.Plane
open PointedPicard AbelianThreeCocycle
open scoped Classical
attribute [local instance] finiteCharacters
abbrev E := Multiplicative (ZMod 2)
abbrev A := E × E
variable {k : Type*} [Field k] (d : E ≃* (E →* kˣ))

def B : Subgroup A where
  carrier := {x | x.1 = x.2}
  one_mem' := rfl
  mul_mem' {x y} h g := congrArg₂ (· * ·) (show x.1 = x.2 from h) (show y.1 = y.2 from g)
  inv_mem' {x} h := congrArg Inv.inv (show x.1 = x.2 from h)

def cross : A →* A →* kˣ :=
  MonoidHom.mk' (fun x => (d x.1).comp (MonoidHom.snd E E)) (fun x y =>
    MonoidHom.ext fun z => by change d (x.1*y.1) z.2 = d x.1 z.2 * d y.1 z.2; rw [map_mul]; rfl)

def q : quadraticForms A kˣ := diagonal A kˣ (ofBicharacter (cross d))

theorem twice (x : E) : x*x = 1 := by
  have h : x ^ Nat.card E = 1 := pow_card_eq_one'
  rw [show Nat.card E = 2 by simp [E],pow_two] at h
  exact h

theorem comm (x y : E) : d x y = d y x := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := E)
  obtain ⟨u,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨v,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  simp only [map_zpow,MonoidHom.zpow_apply,← zpow_mul,mul_comm u v]

def pairing : B →* B →* kˣ := MonoidHom.mk'
  (fun x => (cross d x.val).domRestrict B)
  (fun x y => MonoidHom.ext fun z => DFunLike.congr_fun (map_mul (cross d) x.val y.val) z.val)

def swap : orthogonal (q d).val := ⟨MulEquiv.prodComm,fun x => comm d x.2 x.1⟩

/-- Subgroup, quotient and restricted bicharacter conditions of Corollary 5.6. -/
def Conditions (g : orthogonal (q d).val) : Prop :=
  (∀ b : B, g.val b.val ∈ B) ∧ (∀ x, g.val x / x ∈ B) ∧
    ∀ b c : B, cross d b.val (g.val c.val) = (pairing d c b)⁻¹

theorem conditions {g : orthogonal (q d).val} (h : ∀ b : B, g.val b.val = b.val)
    (s : ∀ x, g.val x / x ∈ B) : Conditions d g := by
  refine ⟨fun b => (h b).symm ▸ b.property,s,fun b c => ?_⟩
  rw [h]
  change d b.val.1 c.val.2 = (d c.val.1 b.val.2)⁻¹
  rw [← show c.val.1 = c.val.2 from c.property,← show b.val.1 = b.val.2 from b.property,
    comm d,← map_inv,inv_eq_of_mul_eq_one_right (twice _)]

variable [IsAlgClosed k] [CharZero k]

theorem perfect : Function.Bijective (pairing d) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y h => ?_,(CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B k).symm⟩
  have e : x.val.1 = y.val.1 := d.injective (MonoidHom.ext fun z =>
    DFunLike.congr_fun h ⟨(z,z),rfl⟩)
  exact Subtype.ext (Prod.ext e ((show x.val.1 = x.val.2 from x.property).symm.trans
    (e.trans (show y.val.1 = y.val.2 from y.property))))

def parameter : Pair (q d) := ⟨B,MulEquiv.ofBijective _ (perfect d),fun _ => rfl⟩

omit [IsAlgClosed k] [CharZero k] in
theorem nonunique : ∃ g h : orthogonal (q d).val, Conditions d g ∧ Conditions d h ∧ g ≠ h := by
  refine ⟨1,swap d,conditions d (fun _ => rfl) (fun x => by rw [show (1 : orthogonal (q d).val).val x = x from rfl,div_self']; exact B.one_mem),
    conditions d (fun x => Prod.ext (show x.val.1 = x.val.2 from x.property).symm x.property) ?_,?_⟩
  · intro x
    change x.2 / x.1 = x.1 / x.2
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_eq_of_mul_eq_one_right (twice _),
      inv_eq_of_mul_eq_one_right (twice _),mul_comm]
  · obtain ⟨x,hx⟩ := exists_ne (1 : E)
    exact fun e => hx (congrArg (fun g : orthogonal (q d).val => (g.val (x,1)).1) e)

theorem actual_boundary : boundary (q d) (parameter d).element = swap d := by
  refine Subtype.ext (MulEquiv.ext fun x => ((parameter d).boundary_iff x _).mpr ?_)
  have h : x / (swap d).val x ∈ B := by
    change x.1 / x.2 = x.2 / x.1
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_eq_of_mul_eq_one_right (twice _),
      inv_eq_of_mul_eq_one_right (twice _),mul_comm]
  refine ⟨h,fun b => ?_⟩
  change d (x.1 / x.2) b.val.2 = d (x.1*b.val.1) (x.2*b.val.2) /
    (d x.1 x.2 * d b.val.1 b.val.2)
  rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right (twice _),
    show b.val.1 = b.val.2 from b.property]
  simp only [map_mul,MonoidHom.mul_apply,comm d b.val.2 x.2]
  rw [eq_comm,div_eq_iff_eq_mul]
  rw [mul_mul_mul_comm, mul_comm (d x.1 x.2) (d x.1 b.val.2), mul_mul_mul_comm]

end CatLib.DavydovNikshych.Plane
