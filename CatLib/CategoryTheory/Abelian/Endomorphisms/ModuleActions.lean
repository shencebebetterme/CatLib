/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:27:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Projective
public import CatLib.CategoryTheory.Abelian.Endomorphisms.Coefficients
public import CatLib.CategoryTheory.Linear.Copower.TensorAdjunction

/-! # Davydov's first proposition for module functors

Let the adjoint and both functors preserve the action of ground modules.
The two composites are then copowers by their value at the unit.
The source category of the forgetful functor can have an arbitrary
module action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory MonoidalLeftAction Functor.LeftLinear Functor.LaxLeftLinear
open scoped ModuleCat
variable {k : Type u} [CommRing k] {C : Type*} [Category* C] [Abelian C]
  {D : Type w} [Category.{u} D] [Abelian D] [Linear k D]
  [MonoidalLeftAction (ModuleCat.{u} k) C] [MonoidalLeftAction (ModuleCat.{u} k) D]
  (q : Copower.Generators k D)
  (L : ModuleCat.{u} k ⥤ C) (H : C ⥤ D) [L.LeftLinear (ModuleCat k)] [H.LeftLinear (ModuleCat k)]
local notation "A" => ModuleCat k
local notation "K" => 𝟙_ (ModuleCat k)
local notation "P" => CategoryTheory.Functor.obj L (K)

/-- The given lineators express the composite as tensoring with a fixed object. -/
def copowerIso : actionRight (A) (H.obj (P)) ≅ L ⋙ H :=
  NatIso.ofComponents
    (fun V => μₗIso H V (P) ≪≫ H.mapIso (μₗIso L V (K) ≪≫ L.mapIso (ρ_ V)))
    (by
      intro V W f
      change f ⊵ₗ H.obj (P) ≫ μₗ H W (P) ≫ H.map (μₗ L W (K) ≫ L.map (ρ_ W).hom) =
        (μₗ H V (P) ≫ H.map (μₗ L V (K) ≫ L.map (ρ_ V).hom)) ≫ H.map (L.map f)
      rw [μₗ_naturality_left_assoc, assoc, ← H.map_comp, ← H.map_comp, μₗ_naturality_left_assoc,
        assoc, ← L.map_comp, ← L.map_comp, selfLeftAction_actionHomLeft, rightUnitor_naturality])

omit [Abelian C] in
include q in
theorem preserves_copowers : PreservesColimitsOfSize.{u,u} (L ⋙ H) := by
  have := Copower.preserves q (H.obj (P))
  exact preservesColimits_of_natIso (copowerIso L H)

variable {L} {U : C ⥤ ModuleCat.{u} k} [U.Faithful] [L.Additive] [U.Additive] [H.Additive]

/-- Davydov, Proposition 1, with the adjoint generator and the module
structures of §2. The target has the ordinary action by copowers. -/
def generatorEquiv (a : L ⊣ U) [U.LeftLinear (ModuleCat k)] [PreservesFiniteColimits H] :
    End H ≃ₐ[k] commutant k H (P) := by
  have := preserves_copowers (Copower.standard k) L U
  have := preserves_copowers q L H
  exact projectiveEquiv H a k

@[simp]
theorem generatorEquiv_apply (a : L ⊣ U) [U.LeftLinear (ModuleCat k)]
    [PreservesFiniteColimits H] (t : End H) :
    (generatorEquiv q H a t).val.asHom = t.asHom.app (P) := rfl

/-- The cofree assertion when the coefficient module is finite projective. -/
def cogeneratorEquiv (b : U ⊣ L) [PreservesFiniteLimits H]
    [Module.Finite k (U.obj (L.obj (ModuleCat.of k k)))]
    [Module.Projective k (U.obj (L.obj (ModuleCat.of k k)))] :
    End H ≃ₐ[k] commutant k H (P) := by
  have := preserves_copowers q L H
  exact finiteCoefficientEquiv H b k

end CatLib.Endomorphisms
