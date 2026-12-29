/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:49:05 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumMonoidal

/-! # The standard quantum trace quotient at positive level

Opening `CatLib.QuantumSL2.Weyl.Principal` equips the original tilting
quotient at the principal root with its fusion structure. The Weyl
comparison and its inverse are linear strong monoidal functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl.Principal
open CategoryTheory MonoidalCategory SlTwo
set_option backward.isDefEq.respectTransparency false

variable (ℓ : ℕ)
local notation "q" => principal ℓ
local notation "h" => principal_primitive ℓ
local notation "E" => su2 (h)

scoped instance stable : TensorStable (Tilting.qtrace (q)).relation :=
  tensorStable (h)

variable [NeZero ℓ]

scoped instance fusion : FusionCategory ℂ (Tilting.Quotient (q)) :=
  fusionCategory (h) (NeZero.pos ℓ)

scoped instance rigid : RigidCategory (Tilting.Quotient (q)) :=
  (fusion ℓ).rigid

scoped instance linear : (E).functor.Linear ℂ :=
  inferInstanceAs ((generators (h)).comparison.functor.Linear ℂ)

scoped instance inverseAdditive : (E).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

scoped instance monoidal : (E).functor.Monoidal :=
  (su2_monoidal (h) (NeZero.pos ℓ) (principal_val ℓ)).some

scoped instance inverseMonoidal : (E).inverse.Monoidal := (E).inverseMonoidal

/-- The two-dimensional module in the quantum quotient. -/
abbrev standard := (Tilting.project (q)).obj (Tilting.standard (q))

/-- The inverse tensor equivalence takes spin one half to the projection
of the two-dimensional module. -/
def inverseSpinHalfIso :
    (E).inverse.obj ((SU2.data ℓ).spinHalf (NeZero.pos ℓ)) ≅ standard ℓ :=
  (E).inverse.mapIso (spinHalfIso (h) (NeZero.pos ℓ)).symm ≪≫ ((E).unitIso.app _).symm

end CatLib.QuantumSL2.Weyl.Principal
