/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:17:04 +08:00
-/
import results.PointedAndGroupTheoretical

open CatLib CategoryTheory

universe u
variable {G k : Type u} [Group G] [Field k]

-- A coboundary twist is tensor equivalent to the trivial twist, even if j(1,1) ≠ 1.
example (j : G → G → kˣ) :
    let ω := associatorCoboundary j
    let η := fun (_ _ _ : G) => (1 : kˣ)
    let hη : IsAssociatorCocycle η := by intro a b c d; simp [η]
    ∃ e : TwistedGradedVec ω (associatorCoboundary_isCocycle j) ≌ TwistedGradedVec η hη,
      Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  dsimp only
  apply TwistedGradedVec.equivalent_of_cohomologyClass_eq
  apply (IsAssociatorCocycle.cohomologyClass_eq_iff _ _).mpr
  exact ⟨j, fun _ _ _ => (one_mul _).symm⟩

#print axioms IsAssociatorCocycle.cohomologyClass_eq_iff
#print axioms TwistedGradedVec.equivalent_of_cohomologyClass_eq

-- Recovery works without a finiteness hypothesis and without a chosen k-linear structure on e.
noncomputable example {H : Type u} [Group H] {ω : G → G → G → kˣ} {η : H → H → H → kˣ}
    (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)
    (e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη) [e.functor.Monoidal] : G ≃* H :=
  TwistedGradedVec.gradingGroupOfEquivalence ω hω hη e

#print axioms TwistedGradedVec.gradingGroupOfEquivalence

-- The category attached to any class inherits the pointed fusion hierarchy for finite G.
noncomputable example [Finite G] (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :
    PointedFusionCategory k (TwistedGradedVec.ofClass ξ) := inferInstance

example [IsAlgClosed k] {C : Type*} [Category.{u} C] [PointedFusionCategory k C] :
    ∃ (H : Type u) (_ : Group H) (_ : Finite H) (e : C ≌ GradedVec k H),
      e.functor.Linear k ∧ Nonempty (MonoidalCategory.curriedTensorPre e.functor ≅
        MonoidalCategory.curriedTensorPost e.functor) := by
  obtain ⟨H, h, t, e, lin, _, μ⟩ := PointedFusionCategory.exists_gradedPresentation (C := C) k
  exact ⟨H, h, t, e, lin, μ⟩

#print axioms TwistedGradedVec.equivalent_ofClass
#print axioms PointedFusionCategory.exists_gradedPresentation

-- An equivalence preserving the labeled simple objects detects equality in H³, over any field.
example {ω η : G → G → G → kˣ} (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)
    (e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη) [e.functor.Linear k] [e.functor.Monoidal]
    (lines : ∀ a : G, Nonempty (e.functor.obj (GradedVec.line k a) ≅ GradedVec.line k a)) :
    hω.cohomologyClass = hη.cohomologyClass :=
  (TwistedGradedVec.equivalent_preserving_lines_iff hω hη).mp ⟨e, inferInstance, ⟨inferInstance⟩, lines⟩

#print axioms TwistedGradedVec.equivalent_preserving_lines_iff

-- A group isomorphism and equality of the pulled-back cohomology classes suffice,
-- with any two groups and no normalization assumptions on the representatives.
example {H : Type u} [Group H] {ω : G → G → G → kˣ} {η : H → H → H → kˣ}
    (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) (f : G ≃* H)
    (eq : hω.cohomologyClass = (hη.comap f.toMonoidHom).cohomologyClass) :
    ∃ e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  (TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass hω hη).mpr ⟨f, eq⟩

#print axioms TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass

-- The comparison is a strong monoidal equivalence for the original tensor structure on C.
example [IsAlgClosed k] {C : Type*} [Category.{u} C] [PointedFusionCategory k C] :
    ∃ (H : Type u) (_ : Group H) (_ : Finite H) (ω : H → H → H → kˣ)
      (hω : IsAssociatorCocycle ω) (e : TwistedGradedVec ω hω ≌ C),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  PointedFusionCategory.exists_twistedGradedEquivalence k

#print axioms PointedFusionCategory.exists_twistedGradedEquivalence

section ModuleOrbits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped MonoidalLeftAction Classical
variable (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
  {M : Type*} [Category.{u} M] [Abelian M] [MonoidalLeftAction (TwistedGradedVec ω hω) M]

example (ss : ∀ m : M, IsFiniteSemisimple m)
    [∀ m : M, (actionRight (TwistedGradedVec ω hω) m).Additive]
    (irr : IsIndecomposableSemisimpleAction (C := TwistedGradedVec ω hω) (M := M))
    (i j : SimpleClass M) :
    letI := TwistedGradedVec.simpleAction ω hω M
    ∃ g : G, g • i = j :=
  ((TwistedGradedVec.indecomposable_iff_pretransitive ω hω M ss).mp irr).exists_smul_eq i j

example [Finite G] [IsAlgClosed k] [Linear k M] [LinearModuleCategory (TwistedGradedVec ω hω) M k]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := TwistedGradedVec ω hω) (M := M)) (i : SimpleClass M) :
    ∃ A : Mon (TwistedGradedVec ω hω), Nonempty (ModuleEquivalence (TwistedGradedVec ω hω) M (RightModules A.X)) := by
  let := TwistedGradedVec.simpleAction ω hω M
  let S := MulAction.stabilizer G i
  obtain ⟨ψ, hψ, e⟩ := TwistedGradedVec.exists_twistedSubgroupModuleEquivalence ω hω i ss irr
  exact ⟨GradedVec.SubgroupAlgebra.algebra S (Set.toFinite _) ψ hψ hω, e⟩
end ModuleOrbits

-- A vanishing bar class produces an actual algebra object on the subgroup.
example (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω) (H : Subgroup G)
    (finite : (H : Set G).Finite) (h : (hω.comap H.subtype).cohomologyClass = 0) :
    ∃ A : Mon (TwistedGradedVec ω hω), A.X = GradedVec.supportedLines k H finite := by
  obtain ⟨ψ, hψ⟩ := (exists_subgroupAlgebraCochain_iff hω H).mpr h
  exact ⟨GradedVec.SubgroupAlgebra.algebra H finite ψ hψ hω, rfl⟩

#print axioms TwistedGradedVec.indecomposable_iff_pretransitive
#print axioms TwistedGradedVec.internalEndIsoStabilizer
#print axioms TwistedGradedVec.exists_stabilizerAlgebra
#print axioms GradedVec.SubgroupAlgebra.algebra
#print axioms exists_subgroupAlgebraCochain_iff
#print axioms TwistedGradedVec.exists_twistedSubgroupModuleEquivalence

example (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
    (H : Subgroup G) (finite : (H : Set G).Finite) (ψ φ : H → H → kˣ)
    (hψ : IsSubgroupAlgebraCochain ω H ψ) (hφ : IsSubgroupAlgebraCochain ω H φ)
    (s : H → kˣ) (hs : ∀ a b, ψ a b * s (a*b) = s a * s b * φ a b) :
    Nonempty (GradedVec.SubgroupAlgebra.algebra H finite ψ hψ hω ≅ GradedVec.SubgroupAlgebra.algebra H finite φ hφ hω) :=
  (GradedVec.SubgroupAlgebra.iso_iff_rescaling H finite hω ψ φ hψ hφ).mpr ⟨s, hs⟩

#print axioms GradedVec.SubgroupAlgebra.iso_iff_rescaling
#print axioms TwistedGradedVec.cosetSimpleEquiv
#print axioms TwistedGradedVec.exists_conjugate_stabilizers

section SubgroupModules
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.MonoidalLeftAction
open GradedVec.SubgroupAlgebra
open scoped Classical
variable [Finite G] {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
  (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)

noncomputable example :
    G ⧸ H ≃ SimpleClass (RightModules (algebra H (Set.toFinite _) ψ hψ hω).X) := by
  let A := algebra H (Set.toFinite _) ψ hψ hω
  let R := RightModules.regular A.X
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let := TwistedGradedVec.simpleAction ω hω (RightModules A.X)
  have ss := semisimple_indecomposable hω H ψ hψ
  let e := TwistedGradedVec.cosetSimpleEquiv ω hω ss.1 ss.2 (SimpleClass.of R)
  exact (Equiv.cast (congrArg (fun K : Subgroup G => G ⧸ K) (stabilizer_regular hω H ψ hψ).symm)).trans e
end SubgroupModules

#print axioms GradedVec.SubgroupAlgebra.semisimple_indecomposable
#print axioms GradedVec.SubgroupAlgebra.stabilizer_regular

section GroupTheoretical
variable [IsAlgClosed k] [CharZero k] [Finite G]
  {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω) (H : Subgroup G)
  (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)

noncomputable example : FusionCategory k (GroupTheoreticalCategory hω H ψ hψ) := inferInstance

noncomputable example : LinearBraidedEquivalence k (Center (GroupTheoreticalCategory hω H ψ hψ))
    (Center (TwistedGradedVec ω hω)) :=
  GroupTheoreticalCategory.centerEquivalence hω H ψ hψ

example {C : Type*} [Category.{u} C] [FusionCategory k C] (hc : IsGroupTheoreticalFusion k C) :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (η : S → S → S → kˣ) (hη : IsAssociatorCocycle η)
      (K : Subgroup S) (φ : K → K → kˣ) (hφ : IsSubgroupAlgebraCochain η K φ)
      (e : C ≌ Bimod (GradedVec.SubgroupAlgebra.algebra K (Set.toFinite _) φ hφ hη)
                       (GradedVec.SubgroupAlgebra.algebra K (Set.toFinite _) φ hφ hη)),
        e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  hc.exists_bimodulePresentation
end GroupTheoretical

#print axioms GroupTheoreticalCategory.fusion
#print axioms GroupTheoreticalCategory.centerEquivalence
#print axioms GroupTheoreticalCategory.isGroupTheoretical
#print axioms IsGroupTheoreticalFusion.exists_bimodulePresentation

section Double
open scoped Classical
variable [Fintype G] {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
  (n : IsNormalizedAssociator ω)

-- Composable conjugation arrows multiply to the arrow labeled xy.
example (g x y : G) :
    TwistedDouble.basis h n (g,x) * TwistedDouble.basis h n (rightConjugation x g,y) =
      ((doubleTheta ω g x y : kˣ) : k) • TwistedDouble.basis h n (g,x*y) := by
  simp only [TwistedDouble.basis_mul, ite_true]

example : Module.finrank k (TwistedDouble.Algebra h n) = Fintype.card G ^ 2 :=
  TwistedDouble.finrank h n

-- A client can use Δ as an algebra map on arbitrary elements of the double.
example (u v : TwistedDouble.Algebra h n) : TwistedDouble.coproduct h n (u * v) =
    TwistedDouble.coproduct h n u * TwistedDouble.coproduct h n v := map_mul _ _ _

example (x : G) : TwistedDouble.counit h n (TwistedDouble.basis h n (1,x)) = 1 := by
  simp [TwistedDouble.counit_basis]

-- CatLib's quasi-bialgebra API uses the same coproduct as the explicit DPR formula.
example : (TwistedDouble.quasiBialgebra h n).delta = TwistedDouble.coproduct h n := rfl
example : (TwistedDouble.quasiBialgebra h n).associator = TwistedDouble.associator h n := rfl

example : ∃ s : QuasiAntipode (TwistedDouble.quasiBialgebra h n), Function.Bijective s.S :=
  TwistedDouble.isQuasiHopf h n

example (g : G) : ((TwistedDouble.quasiAntipode h n).S (TwistedDouble.basis h n (g,1))).unop =
    TwistedDouble.basis h n (g⁻¹,1) := TwistedDouble.antipode_projection h n g

noncomputable example {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : TwistedDouble.RightRepresentation h n V) : Center (TwistedGradedVec ω h) :=
  TwistedDouble.representationCenter ρ

noncomputable example {V : Type u} [AddCommGroup V] [Module k V] (ρ : TwistedDouble.RightRepresentation h n V)
    (a x : G) : TwistedDouble.flux ρ a ≃ₗ[k] TwistedDouble.flux ρ (rightConjugation x a) :=
  TwistedDouble.fluxTransport ρ x (GradedVec.ConjugationAction.target_eq a x)

example : (TwistedDouble.centerFunctor (h := h) (n := n)).Faithful := inferInstance

example : (TwistedDouble.centerFunctor (h := h) (n := n)).EssSurj := inferInstance

example : (TwistedDouble.centerFunctor (h := h) (n := n)).Full := inferInstance

noncomputable example :
    TwistedDouble.RightModules h n ≌ Center (TwistedGradedVec ω h) :=
  TwistedDouble.centerEquivalence

example : (TwistedDouble.braidedCenterEquivalence h n).functor.Linear k := inferInstance
noncomputable example : (TwistedDouble.braidedCenterEquivalence h n).functor.Braided := inferInstance
noncomputable example : (TwistedDouble.braidedCenterEquivalence h n).inverse.Braided := inferInstance

example (Z : Center (TwistedGradedVec ω h)) :
    TwistedDouble.asRightModule ((TwistedDouble.braidedCenterEquivalence h n).functor.obj Z) =
      TwistedDouble.recoveredModule n Z := rfl

noncomputable example (Z : Center (TwistedGradedVec ω h)) :
    (TwistedDouble.centerFunctor (h := h) (n := n)).obj (TwistedDouble.recoveredModule n Z) ≅ Z :=
  TwistedDouble.recoveryIso n Z

noncomputable example (Z : Center (TwistedGradedVec ω h)) :
    TwistedDouble.RightRepresentation h n (∀ a : G, Z.1.obj.obj ⟨a⟩) :=
  (TwistedGradedVec.conjugationAction Z).totalRepresentation h n

example (V : TwistedGradedVec ω h) (β : HalfBraiding V) :
    (TwistedGradedVec.halfBraidingEquivAction V).symm
      ((TwistedGradedVec.halfBraidingEquivAction V) β) = β :=
  Equiv.symm_apply_apply _ _
-- The classification constructs a simple module from projective operators.
example (g : G) (P : ProjectiveIrrep (centralizerMultiplier ω g)) :
    Simple (TwistedDouble.simpleModule h n P) := inferInstance

noncomputable example :
    (Σ c : ConjClasses G, ProjectiveIrrepClass (centralizerMultiplier ω
      (TwistedDouble.classRep c))) ≃ SimpleClass (TwistedDouble.Rep h n) :=
  TwistedDouble.simpleClassification h n

example (c : ConjClasses G) (P : ProjectiveIrrep (centralizerMultiplier ω
    (TwistedDouble.classRep c))) :
    TwistedDouble.simpleClassification h n ⟨c,Quotient.mk _ P⟩ =
      SimpleClass.of (TwistedDouble.simpleModule h n P) := rfl

section
variable [IsAlgClosed k] [CharZero k]

noncomputable example : FusionCategory k (TwistedDouble.Rep h n) := inferInstance

example (M : TwistedDouble.Rep h n) :
    fusionFPDim k M = (Module.finrank k (TwistedDouble.underlying h n M) : ℝ) :=
  TwistedDouble.fpDim_eq_finrank h n M

noncomputable example :
    DoubleTriple ω ≃ ClosedSimpleClasses k (TwistedDouble.Rep h n) :=
  TwistedDouble.subcategoryClassification h n

example (P : DoubleTriple ω) (M : TwistedDouble.Rep h n) :
    (TwistedDouble.subcategoryClassification h n P).property M ↔
      P.objects h ((TwistedDouble.braidedCenterEquivalence h n).inverse.obj M) :=
  TwistedDouble.subcategoryClassification_iff h n P M

example (H K : Subgroup G) (ψ : H → H → kˣ) (φ : K → K → kˣ)
    (hψ : IsSubgroupAlgebraCochain ω H ψ) (hφ : IsSubgroupAlgebraCochain ω K φ)
    (mor : AlgebraMoritaEquivalent
      (GradedVec.SubgroupAlgebra.algebra H (Set.toFinite _) ψ hψ h)
      (GradedVec.SubgroupAlgebra.algebra K (Set.toFinite _) φ hφ h)) :
    Nonempty (TwistedDouble.subgroupLagrangian h n H ψ hψ ≅
      TwistedDouble.subgroupLagrangian h n K φ hφ) :=
  TwistedDouble.subgroupLagrangian_iso_of_morita h n H ψ hψ K φ hφ mor

example (P : TwistedEtaleDatum ω) (f g : P.F) :
    P.ε (Subgroup.inclusion P.le f) g = P.γ f g / P.γ (f*g*f⁻¹) f :=
  P.epsilon_on_F f g

attribute [local instance] FusionCenter.centerRigid FusionCategory.center

example (P : TwistedEtaleDatum ω) :
    fusionFPDim k (P.centerObject h n) = (P.H.index : ℝ) * Nat.card P.F :=
  P.fpDim h n

example (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ) :
    IsLagrangianAlgebra k (TwistedDouble.subgroupLagrangian h n H ψ hψ).X :=
  TwistedDouble.subgroupLagrangian_lagrangian h n H ψ hψ

example (L : Mon (TwistedDouble.Rep h n)) (lag : IsLagrangianAlgebra k L.X) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ),
      Nonempty (L ≅ TwistedDouble.subgroupLagrangian h n H ψ hψ) :=
  (TwistedDouble.lagrangian_iff_subgroup h n L).mp lag
end

end Double

section ComplexDouble
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

example (g : G) (P : ProjectiveIrrep (centralizerMultiplier ω g)) :
    TwistedDouble.quantumDim h n (TwistedDouble.simpleModule h n P) =
      (Nat.card (conjugatesOf g) : ℂ) * Module.finrank ℂ P.space :=
  TwistedDouble.quantumDim_simpleModule h n P

open TwistedGradedVec FusionCenter CategoryTheory.MonoidalCategory
attribute [local instance] centerRigid fusionCategory_center

example [Fintype (SimpleClass (TwistedGradedVec ω h))] (i j : TwistedDouble.SimpleLabel ω) :
    centerNormalizedS (normalizedPivot h) (centerRibbon h)
      (TwistedDouble.centerClassification h n i) (TwistedDouble.centerClassification h n j) =
    TwistedDouble.labelS i j :=
  TwistedDouble.normalizedS_label h n i j

example (i j l : TwistedDouble.SimpleLabel ω) :
    letI := TwistedDouble.labelFintype h n
    (Module.finrank ℂ (TwistedDouble.labelModule h n l ⟶
      TwistedDouble.labelModule h n i ⊗ TwistedDouble.labelModule h n j) : ℂ) =
      TwistedDouble.fusionSum i j l := by
  let := TwistedDouble.labelFintype h n
  exact TwistedDouble.fusionMultiplicity_label h n i j l

example (z : TwistedDouble.SimpleLabel ω) :
    twistScalar ℂ (centerRibbon h) (TwistedDouble.centerClassification h n z) =
      TwistedDouble.labelT z :=
  TwistedDouble.twistScalar_label h n z

attribute [local instance] FusionCategory.center

example (P : TwistedEtaleDatum ω) : IsConnectedEtaleAlgebraObject ℂ (P.algebra h n).X :=
  P.connectedEtale h n

example (P : TwistedEtaleDatum ω) :
    letI := LocalModules.braidedFusion ℂ (P.algebra h n).X (P.connectedEtale h n)
    letI := (LocalModules.braidedFusion ℂ (P.algebra h n).X (P.connectedEtale h n)).rigid
    fusionGlobalFPDim (C := LocalModules (P.algebra h n).X) ℂ =
      (Nat.card (P.H ⧸ P.F.subgroupOf P.H) : ℝ) ^ 2 :=
  P.local_globalFPDim h n

example (P : TwistedEtaleDatum ω) :
    HasIndependentAction ℂ (P.localCover h n).toMon (P.H ⧸ P.F.subgroupOf P.H) :=
  P.localCover_action h n

example (P : TwistedEtaleDatum ω) :
    letI := LocalModules.braidedFusion ℂ (P.algebra h n).X (P.connectedEtale h n)
    letI := (LocalModules.braidedFusion ℂ (P.algebra h n).X (P.connectedEtale h n)).rigid
    IsLagrangianAlgebra ℂ (P.localCover h n).X := P.localCover_lagrangian h n

example (H : Subgroup G) (γ : H → H → ℂˣ) (hγ : IsSubgroupAlgebraCochain ω H γ) :
    IsLagrangianAlgebra ℂ (hγ.fullSupport.algebra h n).X :=
  (hγ.fullSupport.lagrangian_iff h n).mpr rfl

noncomputable example (H : Subgroup G) (γ : H → H → ℂˣ) (hγ : IsSubgroupAlgebraCochain ω H γ) :
    hγ.fullSupport.algebra h n ≅ subgroupFullCenter h H γ hγ :=
  TwistedEtaleDatum.fullSupportIsoFullCenter h n hγ

example (H K : Subgroup G) (γ : H → H → ℂˣ) (ψ : K → K → ℂˣ)
    (hγ : IsSubgroupAlgebraCochain ω H γ) (hψ : IsSubgroupAlgebraCochain ω K ψ)
    (mor : AlgebraMoritaEquivalent
      (GradedVec.SubgroupAlgebra.algebra H (Set.toFinite _) γ hγ h)
      (GradedVec.SubgroupAlgebra.algebra K (Set.toFinite _) ψ hψ h)) :
    Nonempty (hγ.fullSupport.algebra h n ≅ hψ.fullSupport.algebra h n) :=
  TwistedEtaleDatum.fullSupport_iso_of_morita h n hγ hψ mor

example (L : Mon (Center (TwistedGradedVec ω h))) (hL : IsConnectedEtaleAlgebraObject ℂ L.X) :
    ∃ P : TwistedEtaleDatum ω, Nonempty (L ≅ P.algebra h n) :=
  (connectedEtale_iff_datum h n L).mp hL

example (u : IsUnitaryAssociator ω) (L : Mon (Center (TwistedGradedVec ω h)))
    (hL : IsConnectedEtaleAlgebraObject ℂ L.X) :
    ∃ P : TwistedEtaleDatum ω, P.IsUnitary ∧ Nonempty (L ≅ P.algebra h n) :=
  (connectedEtale_iff_unitaryDatum h n u L).mp hL

example (P : TwistedEtaleDatum ω) (u : P.IsUnitary) (x : P.H) (a : P.F) :
    Circle.toUnits (u.epsilonCircle x a) = P.ε x a := Units.ext rfl

-- The quotient is the actual group H/F, and the equivalence acts on local A-modules.
example (P : TwistedEtaleDatum ω) :
    let Q := P.H ⧸ P.F.subgroupOf P.H
    ∃ (η : Q → Q → Q → ℂˣ) (hη : IsAssociatorCocycle η),
      IsNormalizedAssociator η ∧ IsUnitaryAssociator η ∧
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules (P.algebra h n).X)
        (Center (TwistedGradedVec η hη))) :=
  P.exists_local_center_equivalence h n

-- Start from the input algebra, with no choice of subgroup or graded point.
example (u : IsUnitaryAssociator ω) (A : Mon (Center (TwistedGradedVec ω h)))
    (et : IsConnectedEtaleAlgebraObject ℂ A.X) :
    letI := et.1.1
    ∃ P : TwistedEtaleDatum ω, Nonempty (A ≅ P.algebra h n) ∧
      let Q := P.H ⧸ P.F.subgroupOf P.H
      ∃ (η : Q → Q → Q → ℂˣ) (hη : IsAssociatorCocycle η),
        Nonempty (LinearBraidedEquivalence ℂ (LocalModules A.X) (Center (TwistedGradedVec η hη))) := by
  let := et.1.1
  obtain ⟨P,_,e,_,_,_,η,hη,_,_,E⟩ := connectedEtale_condensation h n u A et
  exact ⟨P,e,η,hη,E⟩

example (L : Mon (Center (TwistedGradedVec ω h))) (lag : IsLagrangianAlgebra ℂ L.X) :
    ∃ (H : Subgroup G) (γ : H → H → ℂˣ) (hγ : IsSubgroupAlgebraCochain ω H γ),
      Nonempty (L ≅ hγ.fullSupport.algebra h n) :=
  (lagrangian_iff_fullSupport h n L).mp lag

example (u : IsUnitaryAssociator ω) (L : Mon (Center (TwistedGradedVec ω h)))
    (lag : IsLagrangianAlgebra ℂ L.X) :
    ∃ (H : Subgroup G) (γ : H → H → Circle)
      (law : IsSubgroupAlgebraCochain ω H (fun a b => Circle.toUnits (γ a b))),
      Nonempty (L ≅ law.fullSupport.algebra h n) :=
  (lagrangian_iff_circle_fullSupport h n u L).mp lag

end ComplexDouble

#print axioms TwistedDouble.basis_mul
#print axioms TwistedDouble.sum_basis_one
#print axioms TwistedDouble.finrank
#print axioms doubleTheta_centralizer
#print axioms conjugationCochain_subgroup
#print axioms doubleTheta_conjugationCochain
#print axioms TwistedDouble.coproduct
#print axioms TwistedDouble.coproduct_basis
#print axioms TwistedDouble.counit_left
#print axioms TwistedDouble.counit_right
#print axioms TwistedDouble.quasiBialgebra
#print axioms TwistedDouble.quasi_coassoc
#print axioms TwistedDouble.antipode_bijective
#print axioms TwistedDouble.isQuasiHopf
#print axioms TwistedDouble.rMatrix_intertwines
#print axioms TwistedDouble.representationCenter
#print axioms TwistedGradedVec.halfBraidingEquivAction
#print axioms GradedVec.ConjugationAction.totalRepresentation_basis
#print axioms TwistedDouble.centerFunctor_faithful
#print axioms TwistedDouble.recoveryIso
#print axioms TwistedDouble.centerEquivalence
#print axioms TwistedDouble.tensorVector_transport
#print axioms TwistedDouble.tensorVector_basis
#print axioms TwistedDouble.associator_tensorVector
#print axioms TwistedDouble.braiding_tensorVector
#print axioms TwistedDouble.exists_braidedCenterEquivalence
#print axioms FGModuleCat.simple_iff_isSimpleModule
#print axioms TwistedDouble.simple_iff_orbit_irreducible
#print axioms ConjugacySection.restrictionIso
#print axioms ConjugacySection.finrank_induced
#print axioms TwistedDouble.exists_unique_simple_of_projective
#print axioms TwistedDouble.simpleClassification
#print axioms TwistedDouble.repFusion
#print axioms TwistedDouble.globalFPDim
#print axioms TwistedDouble.fpDim_simpleModule
#print axioms TwistedGradedVec.centerRibbon_modular
#print axioms TwistedDouble.quantumDim_simpleModule
#print axioms TwistedGradedVec.centerTrace_eq_totalTrace
#print axioms TwistedGradedVec.hopfLink_eq_sum
#print axioms TwistedDouble.normalizedS_label
#print axioms FusionCenter.center_verlinde
#print axioms TwistedDouble.fusionMultiplicity_label
#print axioms FusionCenter.twist_on_simple_component
#print axioms TwistedGradedVec.twist_on_flux
#print axioms TwistedDouble.twistScalar_label
#print axioms DoubleTriple.centralizer_subcategory
#print axioms TwistedDouble.subcategoryClassification
#print axioms TwistedDouble.subcategoryClassification_iff
#print axioms FullCenter.canonicalComparison_isMonHom
#print axioms FullCenter.lagrangian
#print axioms IsLagrangianAlgebra.isIso
#print axioms TwistedGradedVec.exists_subgroupFullCenter
#print axioms TwistedDouble.lagrangian_iff_subgroup
#print axioms TwistedDouble.subgroupLagrangian_iso_of_morita
#print axioms IsSubgroupAlgebraCochain.fullSupport
#print axioms TwistedEtaleDatum.epsilon_on_F
#print axioms TwistedEtaleDatum.fpDim
#print axioms TwistedEtaleDatum.algebra_comm
#print axioms TwistedEtaleDatum.simple_regular
#print axioms TwistedEtaleDatum.connectedEtale
#print axioms TwistedEtaleDatum.local_globalFPDim
#print axioms TwistedEtaleDatum.lagrangian_iff
#print axioms TwistedGradedVec.exists_etaleDatum
#print axioms TwistedGradedVec.connectedEtale_iff_datum
#print axioms TwistedGradedVec.lagrangian_iff_fullSupport
#print axioms TwistedGradedVec.connectedEtale_iff_unitaryDatum
#print axioms IsAssociatorCocycle.exists_normalized
#print axioms PointedFusionCategory.exists_normalizedPresentation
#print axioms CentralCondensation.lagrangian_end_finrank
#print axioms CentralCondensation.pointed_of_end_finrank
#print axioms TwistedEtaleDatum.localCover_lagrangian
#print axioms TwistedEtaleDatum.localCover_action
#print axioms TwistedEtaleDatum.translationPoint_injective
#print axioms TwistedEtaleDatum.gamma_coboundary
#print axioms TwistedEtaleDatum.epsilon_action
#print axioms TwistedEtaleDatum.epsilon_product
#print axioms TwistedEtaleDatum.epsilon_comm
#print axioms IsAssociatorCocycle.exists_unitary
#print axioms LocalModules.fromExtension_lagrangian_iff
#print axioms CentralCondensation.exists_pointedCenter
#print axioms TwistedGradedVec.end_embedding_of_unitMultiplicity
#print axioms HasIndependentAction.exists_centerEquivalence
#print axioms TwistedEtaleDatum.exists_local_center_equivalence
#print axioms TwistedGradedVec.connectedEtale_condensation
#print axioms TwistedGradedVec.lagrangian_iff_circle_fullSupport
#print axioms FullCenter.algebraIso_of_morita
#print axioms FullCenter.central_of_epi
#print axioms FullCenter.lift_isMonHom
#print axioms TwistedEtaleDatum.fullSupportIsoFullCenter
#print axioms TwistedEtaleDatum.fullSupport_iso_of_morita
