/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:39:09 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Monoidal
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory
public import CatLib.HopfAlgebra.Quantum.FiberGauge

/-! # The forgetful quasi-fiber functor (EGNO 5.12.7)

The usual vector space comparisons at the tensor product and unit are
identities. Exactness of tensoring follows from splitting after forgetting
the action, even for an infinite-dimensional quasi-bialgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra

open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H)

set_option backward.isDefEq.respectTransparency false

open FiniteModuleRep Limits

/-- The ordinary addition of intertwiners is compatible with tensor products. -/
theorem monoidalPreadditive :
    letI := Q.monoidalCategory
    MonoidalPreadditive (FiniteModuleRep k H) := by
  let := Q.monoidalCategory
  exact {
    whiskerLeft_zero := fun {X Y Z} =>
      hom_ext (MonoidalPreadditive.tensor_zero (𝟙 X.V) (Y := Y.V) (Z := Z.V))
    zero_whiskerRight := fun {X Y Z} =>
      hom_ext (MonoidalPreadditive.zero_tensor (𝟙 X.V) (W := Y.V) (X := Z.V))
    whiskerLeft_add := fun {X _ _} f g =>
      hom_ext (MonoidalPreadditive.tensor_add (𝟙 X.V) f.hom g.hom)
    add_whiskerRight := fun {X _ _} f g =>
      hom_ext (MonoidalPreadditive.add_tensor f.hom g.hom (𝟙 X.V)) }

/-- The ordinary ground field action is compatible with tensor products. -/
theorem monoidalLinear :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    MonoidalLinear k (FiniteModuleRep k H) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  exact {
    whiskerLeft_smul := fun X {_ _} r f => hom_ext (by
      change (𝟙 X.V ⊗ₘ r • f.hom) = r • (𝟙 X.V ⊗ₘ f.hom)
      simp)
    smul_whiskerRight := fun r {_ _} f X => hom_ext (by
      change (r • f.hom ⊗ₘ 𝟙 X.V) = r • (f.hom ⊗ₘ 𝟙 X.V)
      simp) }

/-- Forgetting the action is a quasi-fiber functor with identity comparisons. -/
def quasiFiberStructure :
    letI := Q.monoidalCategory
    QuasiFiberStructure k (forget k H) := by
  letI := Q.monoidalCategory
  exact {
    base := {
      faithful := inferInstance
      linear := inferInstance
      preservesFiniteLimits := inferInstance
      preservesFiniteColimits := inferInstance
      finite := fun X => X.finite }
    unitIso := Iso.refl _
    tensorIso := Iso.refl _ }

/-- The forgetful quasi-fiber functor is normalized on both sides. -/
theorem quasiFiberStructure_isNormalized :
    letI := Q.monoidalCategory
    Q.quasiFiberStructure.IsNormalized := by
  let := Q.monoidalCategory
  constructor
  · intro X
    change 𝟙 (𝟙_ (ModuleCat.{u} k)) ▷ X.V ≫ 𝟙 _ ≫ (λ_ X.V).hom = (λ_ X.V).hom
    simp
  · intro X
    change X.V ◁ 𝟙 (𝟙_ (ModuleCat.{u} k)) ≫ 𝟙 _ ≫ (ρ_ X.V).hom = (ρ_ X.V).hom
    simp

/-- The only endomorphisms of the tensor unit are the scalars. -/
theorem unit_scalars : Function.Bijective (algebraMap k (End Q.unit)) := by
  have scalar (a : k) (r : k) :
      (algebraMap k (End Q.unit) a).asHom.hom.hom r = a * r := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro a b h
    simpa only [scalar, mul_one] using congrArg (fun t : End Q.unit => t.asHom.hom.hom (1 : k)) h
  · intro t
    let f : k →ₗ[k] k := t.asHom.hom.hom
    refine ⟨f 1, End.ext (hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (r : k) => ?_)))⟩
    rw [scalar]
    exact (mul_comm _ _).trans ((map_smul f r (1 : k)).symm.trans (by simp [f]; rfl))

/-- The finite-dimensional modules of any quasi-bialgebra form a ring category. -/
theorem ringCategory :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    RingCategory k (FiniteModuleRep k H) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := Q.monoidalLinear
  let := Q.quasiFiberStructure.base.locallyFinite
  refine { unit_scalars := Q.unit_scalars, exact_left := ?_, exact_right := ?_ }
  · intro X S hs
    apply ShortExact.reflects_shortExact_of_faithful (forget k H)
    exact ((hs.map_of_exact (forget k H)).splittingOfProjective.map (tensorLeft X.V)).shortExact
  · intro X S hs
    apply ShortExact.reflects_shortExact_of_faithful (forget k H)
    exact ((hs.map_of_exact (forget k H)).splittingOfProjective.map (tensorRight X.V)).shortExact

end CatLib.QuasiBialgebra
