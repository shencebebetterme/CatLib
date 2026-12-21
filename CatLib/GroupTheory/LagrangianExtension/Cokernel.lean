/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:35:49 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Restriction
public import CatLib.GroupTheory.LagrangianExtension.Trivial
public import CatLib.GroupTheory.ObstructionSurjective

/-! # The natural Tate target of the obstruction to a quadratic refinement -/
@[expose] public section
noncomputable section
namespace CatLib.SelfDualExt
open ScalarCocycle
universe u
variable {A B C k : Type u} [CommGroup A] [CommGroup B] [CommGroup C] [Field k]

open SwapCohomology Additive

abbrev Characters (k B : Type u) [Field k] [CommGroup B] := Additive (B →* kˣ)

def dualMap (k : Type u) [Field k] (f : A →* B) : Characters k B →+ Characters k A :=
  AddMonoidHom.mk' (fun χ : Characters k B => ofMul (χ.toMul.comp f)) fun _ _ => rfl

set_option backward.isDefEq.respectTransparency false in
def evaluate (k B : Type u) [Field k] [CommGroup B] :
    modTwo (Characters k B) →+ Characters k (twoTorsion B) :=
  modTwoLift (B := Characters k B) (D := Characters k (twoTorsion B))
    (dualMap k (twoTorsion B).subtype) (by
    intro χ
    apply toMul.injective
    apply MonoidHom.ext
    intro x
    change χ.toMul x * χ.toMul x = 1
    rw [← pow_two,← map_pow,show x.val ^ 2 = 1 from x.property,map_one])

variable [IsAlgClosed k] [CharZero k] [Finite B] [Finite A]

/-- Restriction to B[2] identifies characters modulo squares with the obstruction group. -/
def signEquiv (k B : Type u) [Field k] [CommGroup B] [IsAlgClosed k] [CharZero k] [Finite B] :
    modTwo (Characters k B) ≃+ Characters k (twoTorsion B) :=
  AddEquiv.ofBijective (evaluate k B) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x
      induction x using QuotientAddGroup.induction_on with | _ χ =>
      intro h
      obtain ⟨ψ,e⟩ := square_root_character χ.toMul (fun z =>
        DFunLike.congr_fun (congrArg Additive.toMul h) z)
      exact (modTwo_eq_zero χ).mpr
        ⟨ofMul ψ,toMul.injective (MonoidHom.ext fun x => (pow_two _).symm.trans (e x))⟩
    · intro y
      obtain ⟨χ,h⟩ := MonoidHom.domRestrict_surjective k (twoTorsion B) y.toMul
      exact ⟨QuotientAddGroup.mk (ofMul χ),congrArg ofMul h⟩)

theorem sign_natural (f : A →* B) (x : modTwo (Characters k B)) :
    signEquiv k A (modTwoMap (dualMap k f) x) =
      dualMap k (onTwo f) (signEquiv k B x) := by
  induction x using QuotientAddGroup.induction_on with | _ χ => rfl

def tate (k B : Type u) [Field k] [CommGroup B] [IsAlgClosed k] [CharZero k] [Finite B] :
    Additive (selfDualExt k B) →+ modTwo (Characters k B) :=
  (signEquiv k B).symm.toAddMonoidHom.comp (obstruction k B).toAdditive

theorem tate_natural (f : A →* B) (a : selfDualExt k B) :
    tate k A (ofMul (restrict f a)) = modTwoMap (dualMap k f) (tate k B (ofMul a)) := by
  apply (signEquiv k A).injective
  rw [sign_natural]
  simp only [tate,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  exact congrArg ofMul (obstruction_natural f a)

theorem tate_surjective : Function.Surjective (tate k B) :=
  (signEquiv k B).symm.surjective.comp (fun χ => by
    obtain ⟨x,h⟩ := obstruction_surjective χ.toMul
    exact ⟨ofMul x,congrArg ofMul h⟩)

theorem tate_zero (a : selfDualExt k B) :
    tate k B (ofMul a) = 0 ↔ obstruction k B a = 1 := by
  change (signEquiv k B).symm (ofMul (obstruction k B a)) = 0 ↔ _
  rw [map_eq_zero_iff _ (signEquiv k B).symm.injective]
  rfl

end CatLib.SelfDualExt
