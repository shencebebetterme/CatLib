/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proof that the central Hopf monad of the representations of a Hopf algebra is given by the
Drinfeld double.
-/
public import CatLib.TensorCategory.Center.Monad.Quasitriangular
public import CatLib.CategoryTheory.Monad.HopfMonad.RMatrixHom
public import CatLib.CategoryTheory.Monoidal.Center.Right
public import CatLib.HopfAlgebra.DrinfeldDoubleInclusion.Centre
public import CatLib.HopfAlgebra.DoubleCenter.CentralIso
public import CatLib.HopfAlgebra.DoubleCenter.FreeCentralizer
public import CatLib.HopfAlgebra.DoubleCenter.InductionBraiding
public import CatLib.HopfAlgebra.DoubleCenter.InductionHopf
public import CatLib.TensorCategory.ModuleAdjoint.RightAction

@[expose] public section
/-!
# The central Hopf monad of `H`-mod is the Drinfeld double

* `Hopf.DrinfeldDouble.centralHopfMonad_iso_doubleMonad_proved`.
-/

universe u

open TensorProduct

namespace Hopf.DrinfeldDouble

open CategoryTheory MonoidalCategory MonoidalOpposite

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

attribute [local instance] DoubleCenter.oppositeRigid fdRepBraidedCategory

open CatLib.Bimonad
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The right half-braidings of the double, their basis formula and their
action on modules give a braided isomorphism over the base. -/
def CentrePresentation (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure)
    (e : s.toMonad ≅ (doubleMonad k H).mop) : Prop :=
  ∃ (γ : ∀ V, HalfBraiding ((FDRep.restrict
      (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).obj V))
    (hγ : ∀ {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W) (Y : (FDRep k H)ᴹᵒᵖ),
      (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
          mopFunctor _).map f ▷ Y ≫ ((γ W).β Y).hom =
        ((γ V).β Y).hom ≫ Y ◁ (FDRep.restrict
          (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).map f),
    (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (V : FDRep k (DrinfeldDouble k H))
        (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V),
      FDRep.underlyingMap ((γ V).β X).hom.unmop (x ⊗ₜ[k] v) =
        ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x) ∧
    (∀ V : FDRep k (DrinfeldDouble k H),
      e.hom.app ((FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
          mopFunctor _).obj V) ≫
        ((Monad.comparison (FDRep.induceAdjunction
          (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))).obj V).a.mop =
        Z.centerAction ⟨_, γ V⟩) ∧
    let F : FDRep k (DrinfeldDouble k H) ⥤ RightCenter (FDRep k H) :=
      MonoidalOpposite.liftToRightCenter
        (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)) γ hγ
    (∃ G : RightCenter (FDRep k H) ⥤ FDRep k (DrinfeldDouble k H),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
    ∃ _ : F.Braided,
      FDRep.underlyingMap (Functor.LaxMonoidal.ε F).unmop.f.unmop = LinearMap.id ∧
      ∀ U V,
        FDRep.underlyingMap (Functor.LaxMonoidal.μ F U V).unmop.f.unmop = LinearMap.id

theorem exists_centre (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure)
    (e : s.toMonad ≅ (doubleMonad k H).mop)
    (hea : ∀ M : FDRep k (DrinfeldDouble k H),
      e.hom.app (mop (DoubleCenter.restrictObj M)) ≫
          ((FDRep.inductionComparison (inrBialgHom k H)).functor.obj M).a.mop =
        Z.centerAction ⟨_, DoubleCenter.rightHalfBraiding M⟩) :
    CentrePresentation k H Z s e :=
  ⟨centreBraiding, centreBraiding_natural, centreBraiding_apply, hea,
    exists_centreFunctor_inverse, exists_centreFunctor_braided⟩

/-- The coend presentation agrees with induction, including the normalized
exchange, the individual actions and the braided comparison. -/
def IsCentralDouble (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure) : Prop :=
  (LeftFusionInvertible s.toMonad ∧ RightFusionInvertible s.toMonad) ∧
    ∃ (e : s.toMonad ≅ (doubleMonad k H).mop) (r : RMatrix s.toMonad),
      r.R.app = s.rMatrix ∧ r.R.Normalized ∧
      Monad.IsQuasitriangularHom e.hom s.rMatrix
        (fun X Y => (FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)
          Y.unmop X.unmop).mop) ∧ CentrePresentation k H Z s e

theorem exists_iso_centre (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure) :
    IsCentralDouble k H Z s := by
  obtain ⟨e, he, hea⟩ := DoubleCenter.exists_iso_inductionMonad s
  exact ⟨s.isHopfMonad, e, s.matrix, rfl, s.normalized, he, exists_centre k H Z s e hea⟩

/-- The central Hopf monad of `H`-mod is `D(H) ⊗_H -`. The comparison
identifies each action on the coend and both quasitriangular structures.
In particular the induction comparison has identity coherence maps. -/
theorem centralHopfMonad_iso_doubleMonad_proved :
    Nonempty (Centralizer (FDRep k H)ᴹᵒᵖ) ∧
    (LeftFusionInvertible (doubleMonad k H) ∧ RightFusionInvertible (doubleMonad k H)) ∧
    (∃ r : RMatrix (doubleMonad k H),
      r.R.app = FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) ∧
      r.R.Normalized ∧
      letI := r.braiding
      let K := FDRep.inductionComparison (inrBialgHom k H)
      ∃ _ : K.functor.Braided,
        FDRep.underlyingMap (Functor.LaxMonoidal.ε K.functor).f = LinearMap.id ∧
        ∀ U V, FDRep.underlyingMap (Functor.LaxMonoidal.μ K.functor U V).f = LinearMap.id) ∧
    ∀ Z : Centralizer (FDRep k H)ᴹᵒᵖ, Nonempty (Unique Z.Structure) ∧
      ∀ s : Z.Structure, IsCentralDouble k H Z s := by
  let hR := isUniversalRMatrix_rMatrix k H
  exact ⟨DoubleCenter.nonempty_centralizer k H, FDRep.inductionMonad_fusion _,
    ⟨FDRep.inductionMatrix _ hR, rfl, FDRep.inductionMatrix_normalized _ hR,
      FDRep.exists_comparison_braided hR⟩, fun Z => ⟨⟨Z.uniqueStructure⟩, exists_iso_centre k H Z⟩⟩

end Hopf.DrinfeldDouble
