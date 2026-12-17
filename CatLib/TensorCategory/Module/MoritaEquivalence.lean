/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:06:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaSurjective

/-! # The equivalences on Hom categories in the Morita theorem

EGNO 7.12.16. Fix a faithful finite exact module category `M`. Postcomposition
identifies `Fun_C(N,P)` with module functors from `Fun_C(M,N)` to
`Fun_C(M,P)` for the reverse tensor product of the dual of `C` relative to `M`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite
universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

variable (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (exactP : IsExactModuleAction C P) (faithful : IsFaithfulModuleCategory C M)

include exactM faithful in
/-- The functor on Hom categories in (7.36) is an equivalence. -/
theorem moritaHom_isEquivalence : (moritaHom k M exactN exactP).IsEquivalence := by
  let h := moritaHomFullyFaithful k M exactM exactN exactP faithful
  exact ⟨h.faithful, h.full, moritaHom_essSurj k M exactM exactN exactP faithful⟩

/-- The equivalence is induced by postcomposition with the given module functor. -/
def moritaHomEquivalence :
    letI := RightExactModuleFunctor.abelian k C M N
    letI := RightExactModuleFunctor.abelian k C M P
    RightExactModuleFunctor C N P k ≌ RightExactModuleFunctor D X Y k := by
  let := moritaHom_isEquivalence k M exactM exactN exactP faithful
  exact (moritaHom k M exactN exactP).asEquivalence

end CatLib.DualModuleCategory
