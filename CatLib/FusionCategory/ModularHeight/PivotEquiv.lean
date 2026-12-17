/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:48:46 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Modules

/-! # Pivots and cancelling invertible objects

For a dominant central induction with fully faithful lift, pullback and
descent are inverse on twists trivial on the adjoint algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace PivotalDescent

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalCategory D] [RigidCategory D] (F : C ⥤ Center D)
    (dom : ∀ A, ∃ X, Nonempty (Retract A (F.obj X).1))

include dom in
theorem unique_pivot (t : BraidingTwist C) (p q : PivotalStructure D)
    (hp : Induces F t p) (hq : Induces F t q) : p = q := by
  apply (show ∀ {a b : PivotalStructure D}, a.iso = b.iso → a = b by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h; cases h; rfl)
  apply Iso.ext
  ext A
  obtain ⟨X,⟨i⟩⟩ := dom A
  apply (cancel_epi i.r).mp
  change (𝟭 D).map i.r ≫ _ = (𝟭 D).map i.r ≫ _
  rw [p.iso.hom.naturality, q.iso.hom.naturality, ← hp X, ← hq X]

theorem unique_twist [F.Faithful] (t u : BraidingTwist C) (p : PivotalStructure D)
    (ht : Induces F t p) (hu : Induces F u p) (X : C) : t.θ.hom.app X = u.θ.hom.app X := by
  apply F.map_injective
  apply Center.ext
  let : IsIso (centerDrinfeld (F.obj X)) := by
    rw [← centerDrinfeldIso_underlying]
    exact (Center.forget D).map_isIso (drinfeldIso (F.obj X)).hom
  apply (cancel_mono (centerDrinfeld (F.obj X))).mp
  rw [ht X, hu X]
end

section
variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [FusionCategory ℂ D] (F : C ⥤ Center D) [F.Braided] [F.Additive] [F.Linear ℂ]
    [F.Full] [F.Faithful] (dom : ∀ A, ∃ X, Nonempty (Retract A (F.obj X).1))
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)

include dom nd in
/-- All pivots are parametrized by cancelling invertibles, with slope order preserved. -/
theorem correspondence (U : D ⥤ C) (adj : (F ⋙ Center.forget D) ⊣ U) :
    ∃ e : PivotalStructure D ≃
      {g : (Skeleton C)ˣ // (monodromyHom C g).app (U.obj (𝟙_ D)) ≫
        r.θ.hom.app (U.obj (𝟙_ D)) = 𝟙 _},
      ∀ p, slopeOrder p = orderOf ((e p).val ^ 2) := by
  let T (g : (Skeleton C)ˣ) := twistBy r (monodromyHom C g)
  let S := {g : (Skeleton C)ˣ // (T g).θ.hom.app (U.obj (𝟙_ D)) = 𝟙 _}
  have ex (p : PivotalStructure D) : ∃ g : S, Induces F (T g.val) p := by
    obtain ⟨s, es⟩ := exists_twistBy r ((centerBraidingTwist p).pullback F)
    obtain ⟨g,rfl⟩ := monodromyHom_surjective ℂ nd s
    have hp : Induces F (T g) p := by
      unfold T
      rw [es]
      exact induces_pullback F p
    exact ⟨⟨g, (fixesUnit_iff F U adj _).mp (fixesUnit_of_induces F _ p hp)⟩,hp⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro p q h
      exact unique_pivot F dom _ p q (hf p) (h.symm ▸ hf q)
    · intro g
      obtain ⟨p,hp⟩ := (exists_induced_iff F (T g.val) dom).mpr
        ((fixesUnit_iff F U adj _).mpr g.property)
      refine ⟨p,Subtype.ext (monodromyHom_injective ℂ nd ?_)⟩
      apply TensorIdentityAut.ext
      intro X
      apply (cancel_mono (r.θ.hom.app X)).mp
      exact unique_twist F _ _ p (hf p) hp X
  exact ⟨Equiv.ofBijective f bij, fun p => order_eq F dom r nd (f p).val p (hf p)⟩
end
end PivotalDescent

namespace ModularHeight
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)

include nd in
/-- The invertible rows of Theorem D parametrize the individual pivots. -/
theorem pivotEquiv :
    letI := RightModules.negativeFusion ℂ A h
    ∃ e : PivotalStructure (RightModules A) ≃
      {g : (Skeleton C)ˣ // (monodromyHom C g).app A ≫ r.θ.hom.app A = 𝟙 A},
      ∀ p, slopeOrder p = orderOf ((e p).val ^ 2) := by
  let := RightModules.negativeFusion ℂ A h
  let := braided A h
  let := additive A h
  let := linear A h
  let := (fullyFaithful A h nd).full
  let := (fullyFaithful A h nd).faithful
  exact PivotalDescent.correspondence (lift A h) (dominant A h) r nd
    (Monad.forget (rightModuleMonad A)) (adj A h)

end ModularHeight
end CatLib
