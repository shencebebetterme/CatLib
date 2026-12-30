/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:06:47 +08:00
-/
module

public import CatLib.GroupTheory.HomLift
public import CatLib.GroupTheory.NonabelianH1

/-! # Correcting pointwise lifts

The defect of a pointwise lift takes values in the kernel, which may be
nonabelian. An explicit equation on kernel-valued functions parametrizes
all corrections. Once one multiplicative lift is known, this becomes the
ordinary crossed homomorphism equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomLift

variable {E H G : Type*} [Group E] [Group H] [Group G] {p : E →* H} {ρ : G →* H}

section
variable (s : Choices p ρ)

/-- Failure of the chosen lifts to respect multiplication. -/
def defect (g h : G) : p.ker :=
  ⟨s.val g * s.val h * (s.val (g*h))⁻¹,MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_mul,map_inv,s.property,s.property,s.property,map_mul,mul_inv_cancel])⟩

/-- No commutativity of the kernel or action law for the chosen lifts
is assumed in this equation. -/
abbrev Corrections := {b : G → p.ker // ∀ g h, b (g*h) =
    b g * MulAut.conjNormal (s.val g) (b h) * defect s g h}

theorem correct_iff (b : G → p.ker) (g h : G) :
    b (g*h) = b g * MulAut.conjNormal (s.val g) (b h) * defect s g h ↔
      (b (g*h)).val * s.val (g*h) = ((b g).val * s.val g) * ((b h).val * s.val h) := by
  rw [Subtype.ext_iff,← mul_left_inj (s.val (g*h))]
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, defect, mul_assoc, inv_mul_cancel_left,
    inv_mul_cancel, mul_one]

/-- Correct the choices by multiplication on the left. -/
def correct (b : Corrections s) : Lift p ρ :=
  ⟨MonoidHom.mk' (fun g => (b.val g).val * s.val g)
    (fun g h => (correct_iff s b.val g h).mp (b.property g h)),
    DFunLike.ext _ _ fun g => by
      change p ((b.val g).val * s.val g) = ρ g
      rw [map_mul, MonoidHom.mem_ker.mp (b.val g).property,one_mul,s.property]⟩

def difference (τ : Lift p ρ) (g : G) : p.ker :=
  ⟨τ.val g * (s.val g)⁻¹,MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_inv,s.property,← MonoidHom.comp_apply,τ.property,mul_inv_cancel])⟩

theorem difference_mul (τ : Lift p ρ) (g : G) :
    (difference s τ g).val * s.val g = τ.val g := inv_mul_cancel_right _ _

/-- All lifts, not just the existence obstruction, are recovered from the
correction equation. -/
def correctionEquiv : Corrections s ≃ Lift p ρ where
  toFun := correct s
  invFun τ := ⟨difference s τ,fun g h => (correct_iff s _ g h).mpr (by
    rw [difference_mul,difference_mul,difference_mul,map_mul])⟩
  left_inv b := Subtype.ext (funext fun g => Subtype.ext (mul_inv_cancel_right _ _))
  right_inv τ := Subtype.ext (DFunLike.ext _ _ (difference_mul s τ))

end

variable (τ : Lift p ρ)

/-- The kernel action associated to a multiplicative lift. -/
def action : G →* MulAut p.ker := MulAut.conjNormal.comp τ.val

def choicesOfLift : Choices p ρ := ⟨τ.val,DFunLike.congr_fun τ.property⟩

theorem defect_of_lift (g h : G) : defect (choicesOfLift τ) g h = 1 := by
  apply Subtype.ext
  change τ.val g * τ.val h * (τ.val (g*h))⁻¹ = 1
  rw [map_mul,mul_inv_cancel]

/-- After a base lift has been chosen, the other lifts are parametrized
by crossed homomorphisms into the kernel. -/
def cocycleEquiv : NonabelianH1.Cocycle (action τ) ≃ Lift p ρ :=
  Equiv.trans
    { toFun := fun z => ⟨z.val,fun g h => by rw [defect_of_lift,mul_one]; exact z.condition g h⟩
      invFun := fun b => ⟨b.val,fun g h => by rw [b.property,defect_of_lift,mul_one]; rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (correctionEquiv (choicesOfLift τ))

theorem cocycleEquiv_apply (z : NonabelianH1.Cocycle (action τ)) (g : G) :
    (cocycleEquiv τ z).val g = (z.val g).val * τ.val g := rfl

/-- Kernel conjugation leaves the prescribed homomorphism unchanged. -/
instance : MulAction p.ker (Lift p ρ) where
  smul a t := ⟨(MulAut.conj a.val).toMonoidHom.comp t.val,
    DFunLike.ext _ _ fun g => by
      change p (a.val * t.val g * a.val⁻¹) = ρ g
      rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp a.property,one_mul,inv_one,mul_one]
      exact DFunLike.congr_fun t.property g⟩
  one_smul t := Subtype.ext (DFunLike.ext _ _ fun g => by
    change 1 * t.val g * 1⁻¹ = t.val g
    simp)
  mul_smul a b t := Subtype.ext (DFunLike.ext _ _ fun g => by
    change a.val * b.val * t.val g * (a.val * b.val)⁻¹ =
      a.val * (b.val * t.val g * b.val⁻¹) * a.val⁻¹
    simp [mul_assoc])

theorem cocycleEquiv_smul (a : p.ker) (z : NonabelianH1.Cocycle (action τ)) :
    cocycleEquiv τ (a • z) = a • cocycleEquiv τ z := by
  refine Subtype.ext (DFunLike.ext _ _ fun g => ?_)
  change (cocycleEquiv τ (a • z)).val g =
    a.val * (cocycleEquiv τ z).val g * a.val⁻¹
  rw [cocycleEquiv_apply,NonabelianH1.smul_val,cocycleEquiv_apply]
  change a.val * (z.val g).val * (τ.val g * a.val * (τ.val g)⁻¹)⁻¹ * τ.val g =
    a.val * ((z.val g).val * τ.val g) * a.val⁻¹
  simp [mul_assoc]

/-- Kernel-conjugacy classes of homomorphic lifts. -/
abbrev Classes (p : E →* H) (ρ : G →* H) := Quotient (MulAction.orbitRel p.ker (Lift p ρ))

/-- With one base lift chosen, equivalence under simultaneous kernel
conjugation is the standard nonabelian first cohomology relation. -/
def classEquiv : NonabelianH1.Classes (action τ) ≃ Classes p ρ :=
  Quotient.congr (cocycleEquiv τ) fun x y => by
    change (∃ g : p.ker, g • y = x) ↔
      ∃ g : p.ker, g • cocycleEquiv τ y = cocycleEquiv τ x
    exact exists_congr fun g => by rw [← cocycleEquiv_smul,(cocycleEquiv τ).injective.eq_iff]

end CatLib.HomLift
