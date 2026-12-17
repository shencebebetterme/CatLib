/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:52:40 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.TwistTensor

/-! # Coherence of the monoidal action on right modules

Twisting scalars by central algebra automorphisms is a monoidal group
action. The comparison maps of the underlying categorical action are
identities on carriers, so their monoidality follows by precomposing
with the epimorphic tensor quotients.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

namespace CentralMonObj

/-- Naturality of `q : U M ⊗ U N ⟶ U(M ⊗_A N)` for two module maps. -/
@[reassoc] theorem tensorQuotient_natural {R : C} [MonObj R] [CentralMonObj R]
    {M N P Q : RightModules R} (f : M ⟶ P) (p : N ⟶ Q) :
    tensorQuotient M N ≫ (f ⊗ₘ p).f = (f.f ⊗ₘ p.f) ≫ tensorQuotient P Q := by
  have eq := Functor.LaxMonoidal.μ_natural (rightModuleMonad R).forget f p
  rw [forget_tensorator, forget_tensorator] at eq
  exact eq.symm

end CentralMonObj

namespace GaloisAlgebra
open CentralMonObj
variable {G : Type*} [Group G] (A : Mon C) (ρ : G →* End A)
  [CentralMonObj A.X] [IsCentralAction A ρ]

local notation "D" => (RightModules A.X)

/-- The scalar-twisting action of `G` is monoidal, with the canonical quotient
comparison `T_g M ⊗_A T_g N ≅ T_g(M ⊗_A N)`. -/
@[instance_reducible] def monoidalAction :
    letI := action A ρ
    MonoidalGroupAction G D := by
  letI := action A ρ
  letI (g : G) : (act D g).Monoidal := twistMonoidal A ρ g
  refine { monoidal := fun g => twistMonoidal A ρ g
           mul_monoidal := fun g h => ?_
           one_monoidal := ?_ }
  · constructor
    · apply Monad.Algebra.Hom.ext
      change (actHom A ρ g⁻¹ ≫ actHom A ρ h⁻¹) ≫ 𝟙 _ = actHom A ρ (g*h)⁻¹
      rw [Category.comp_id, actHom_comp, mul_inv_rev]
    · intro M N
      let f := (mulIso D g h).hom
      let P := (twist A ρ h).obj M
      let Q := (twist A ρ h).obj N
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi (tensorQuotient ((twist A ρ g).obj P) ((twist A ρ g).obj Q))).mp
      change _ ≫ ((twistTensorIso A ρ g P Q).hom.f ≫
        (twistTensorIso A ρ h M N).hom.f) ≫ 𝟙 _ =
        _ ≫ (f.app M ⊗ₘ f.app N).f ≫ (twistTensorIso A ρ (g*h) M N).hom.f
      rw [Category.comp_id, quotient_twistTensorIso_assoc, quotient_twistTensorIso]
      erw [tensorQuotient_natural_assoc, quotient_twistTensorIso]
      change _ = (𝟙 M.A ⊗ₘ 𝟙 N.A) ≫ _
      rw [id_tensorHom_id, Category.id_comp]
  · constructor
    · apply Monad.Algebra.Hom.ext
      change actHom A ρ (1 : G)⁻¹ ≫ 𝟙 _ = 𝟙 A.X
      rw [inv_one, actHom_one, Category.comp_id]
    · intro M N
      let f := (oneIso G D).hom
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi (tensorQuotient ((twist A ρ 1).obj M) ((twist A ρ 1).obj N))).mp
      change _ ≫ (twistTensorIso A ρ 1 M N).hom.f ≫ 𝟙 _ =
        _ ≫ (f.app M ⊗ₘ f.app N).f ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id, quotient_twistTensorIso]
      erw [tensorQuotient_natural]
      change _ = (𝟙 M.A ⊗ₘ 𝟙 N.A) ≫ _
      rw [id_tensorHom_id, Category.id_comp]
      rfl

/-- On carriers the inverse tensorator takes the quotient to the quotient
for the twisted modules. -/
@[reassoc] theorem quotient_twist_δ (g : G) (M N : D) :
    letI := action A ρ
    letI := monoidalAction A ρ
    tensorQuotient M N ≫ (Functor.OplaxMonoidal.δ (act D g) M N).f =
      tensorQuotient ((twist A ρ g).obj M) ((twist A ρ g).obj N) := by
  let := action A ρ
  let := monoidalAction A ρ
  let u := Functor.OplaxMonoidal.δ (act D g) M N
  have e : (twistTensorIso A ρ g M N).hom.f ≫ u.f = 𝟙 _ :=
    congrArg Monad.Algebra.Hom.f (Functor.Monoidal.μ_δ (act D g) M N)
  change tensorQuotient M N ≫ u.f = _
  rw [← quotient_twistTensorIso A ρ g M N, Category.assoc, e, Category.comp_id]

/-- The inverse comparison of the regular module with its twist is `ρ(g)`. -/
theorem twist_η (g : G) :
    letI := action A ρ
    letI := monoidalAction A ρ
    (Functor.OplaxMonoidal.η (act D g)).f = actHom A ρ g := by
  let := action A ρ
  let := monoidalAction A ρ
  have h : actHom A ρ g⁻¹ ≫ (Functor.OplaxMonoidal.η (act D g)).f = 𝟙 A.X :=
    congrArg Monad.Algebra.Hom.f (Functor.Monoidal.ε_η (act D g))
  apply (cancel_epi (actIso A ρ g⁻¹).hom).mp
  exact h.trans (by change _ = actHom A ρ g⁻¹ ≫ actHom A ρ g
                    rw [actHom_comp, mul_inv_cancel, actHom_one])

end GaloisAlgebra
end CatLib
