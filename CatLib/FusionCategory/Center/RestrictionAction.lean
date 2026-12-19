/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:54:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionHom
public import CatLib.GroupTheory.CrossedModule

/-! # Conjugation and equivariance of the negative restriction -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C : Type*) [Category* C]
  [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "Aut" => BraidedAutEquivClass k C
local notation "ind" => braidedInductionHom k C
local notation "St" => trivialOn k (P)

theorem induced_positive (g : Aut) : Restricts (P) ((ind) g) g := by
  induction g using Quotient.inductionOn with
  | _ F => exact ⟨linearMapEquivalence F.equiv.functor,F,rfl,rfl,map_positive _⟩

theorem induced_negative (g : Aut) : Restricts (N) ((ind) g) g := by
  induction g using Quotient.inductionOn with
  | _ F =>
    refine ⟨linearMapEquivalence F.equiv.functor,F,rfl,rfl,?_⟩
    let E := F.reverse
    let := reverseBraiding C
    exact map_positive E.equiv.functor

/-- Equation (59) preserves the stabilizer of the positive section. -/
def conjugatePositive (g : Aut) (m : St) : St :=
  ⟨MulAut.conj ((ind) g) m.val, by
    apply (restricts_one_iff (P) _).mp
    have h := induced_positive k C g
    have j := (restricts_one_iff _ _).mpr m.property
    have t := (h.mul j).mul h.inv
    rw [mul_one,mul_inv_cancel] at t
    exact t⟩

def restrictionAction : Aut →* MulAut (St) :=
  MonoidHom.mk' (fun g => {
    toFun := conjugatePositive k C g
    invFun := conjugatePositive k C g⁻¹
    left_inv := fun m => Subtype.ext <| by
      change MulAut.conj ((ind) g⁻¹) (MulAut.conj ((ind) g) m.val) = _
      rw [map_inv,map_inv,MulAut.inv_apply_self]
    right_inv := fun m => Subtype.ext <| by
      change MulAut.conj ((ind) g) (MulAut.conj ((ind) g⁻¹) m.val) = _
      rw [map_inv,map_inv,MulAut.apply_inv_self]
    map_mul' := fun m n => Subtype.ext (map_mul (MulAut.conj ((ind) g)) m.val n.val)
  }) (fun g h => by
    apply MulEquiv.ext
    intro m
    apply Subtype.ext
    change MulAut.conj ((ind) (g*h)) m.val = MulAut.conj ((ind) g) (MulAut.conj ((ind) h) m.val)
    rw [map_mul,map_mul]
    rfl)

theorem restrictionAction_val (g : Aut) (m : St) :
    (restrictionAction k C g m).val = (ind) g * m.val * ((ind) g)⁻¹ := rfl

theorem restriction_equivariant (g : Aut) (m : St) :
    restrictionHom k C (restrictionAction k C g m) = g * restrictionHom k C m * g⁻¹ := by
  rw [restriction_eq_iff,restrictionAction_val]
  have t := induced_negative k C g
  exact (t.mul (restricts_negative m)).mul t.inv

/-- When the two sections detect symmetries, equivariance implies Peiffer. -/
def crossedModuleOfInjective (h : Function.Injective (restrictionHom k C)) :
    CrossedModule (St) (Aut) where
  boundary := restrictionHom k C
  action := restrictionAction k C
  equivariant := restriction_equivariant k C
  peiffer m n := h (by rw [restriction_equivariant,map_mul,map_mul,map_inv])

end CatLib.FusionCenter
