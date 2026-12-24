/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:27:21 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ShiftEquiv

/-! # Dimension of a relative extension quotient
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z : C} {i : X ⟶ Y} {q : Y ⟶ Z}

namespace AllowableExact
open Bar
variable {L : D ⥤ C} (a : L ⊣ U)
  (h : AllowableExact U i q)

local notation "G" => Adjunction.toComonad a
local notation "ε" => Adjunction.counit a
local notation "P" => Bar.power (Comonad.toFunctor (Adjunction.toComonad a))
local notation "T" => Bar.term (Comonad.toFunctor (Adjunction.toComonad a))
local notation "∂" => Bar.d (Adjunction.counit a)
local notation "R" => Bar.augmented (Adjunction.counit a)

variable [Preadditive D] [U.Additive]

attribute [local instance] powerAdditive
attribute [local instance] additive

variable (k : Type*) [Field k] [Linear k C] (N : C) (n : ℕ)
local notation "H" => fun M j => HomologicalComplex.homology (Bar.complex (ε) M k N) j

variable [U.Faithful] (pY : IsProjectiveRelativeTo U Y)
open Module

variable [Module.Finite k (X ⟶ N)] [Module.Finite k (Y ⟶ N)]

include h in
omit [Preadditive D] [U.Additive] [U.Faithful] [Module.Finite k (X ⟶ N)] in
theorem finrank_precomposition :
    finrank k (LinearMap.range (Linear.leftComp k N i)) + finrank k (Z ⟶ N) =
      finrank k (Y ⟶ N) := by
  let := h.epi
  have hq : Function.Injective (Linear.leftComp k N q) := fun _ _ e => (cancel_epi q).mp e
  have e : LinearMap.ker (Linear.leftComp k N i) = LinearMap.range (Linear.leftComp k N q) := by
    ext f
    refine ⟨fun w => ⟨h.desc f w, h.q_desc _ _⟩, ?_⟩
    rintro ⟨g, rfl⟩
    change i ≫ q ≫ g = 0
    rw [← assoc, h.zero, zero_comp]
  have r := (Linear.leftComp k N i).finrank_range_add_finrank_ker
  rwa [e, LinearMap.finrank_range_of_inj hq] at r

include h pY in
omit [Module.Finite k (Y ⟶ N)] in
theorem finite_first : Module.Finite k (H Z 1) :=
  Module.Finite.of_surjective _ (h.quotientMap_surjective a k N pY)

include h pY in
theorem finrank_first :
    finrank k (H Z 1) + finrank k (Y ⟶ N) = finrank k (X ⟶ N) + finrank k (Z ⟶ N) := by
  rw [(h.quotientEquiv a k N pY).finrank_eq, ← h.finrank_precomposition k N, ← add_assoc,
    Submodule.finrank_quotient_add_finrank]

end AllowableExact

end CatLib
