/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:45 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.FirstExchange
public import CatLib.RepresentationTheory.JucysMurphy

/-! # Spectrum of the first-strand exchange operator -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory InvolutiveCrossing
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [SymmetricCategory C] [Preadditive C] [Linear k C]
  (X Y Z : C) (n : ℕ)

variable (k) in
def firstAction : Representation k (Equiv.Perm (Fin (n+1)))
    (Z ⟶ power (tensorLeft X) Y (n+1)) where
  toFun g := Linear.rightComp k Z ((leftCrossing X).permutationAction Y (n+1) g).asHom
  map_one' := by ext; simp; erw [map_one,End.one_asHom,Category.comp_id]
  map_mul' g h := by ext; simp; erw [map_mul,End.mul_asHom]; rfl

variable [CharZero k] [IsAlgClosed k]

theorem exchangeSum_eigenvalue
    [FiniteDimensional k (Z ⟶ power (tensorLeft X) Y (n+1))]
    (z : k) (v : Z ⟶ power (tensorLeft X) Y (n+1)) (ne : v ≠ 0)
    (e : v ≫ exchangeSum X Y n = z • v) : ∃ a : ℤ, (a:k) = z := by
  apply JucysMurphy.eigenvalue_int (firstAction k X Y Z n)
  refine (Submodule.ne_bot_iff _).mpr ⟨v,Module.End.mem_eigenspace_iff.mpr ?_,ne⟩
  rw [JucysMurphy.operator,LinearMap.sum_apply,← e,exchangeSum,Preadditive.comp_sum]
  rfl

end CatLib.OrientedBrauer
