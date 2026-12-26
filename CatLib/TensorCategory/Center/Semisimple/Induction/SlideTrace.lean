/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.AdjointTrace
public import CatLib.TensorCategory.Center.Semisimple.Induction.Fusion
public import CatLib.TensorCategory.Center.Semisimple.Rotation

@[expose] public section
open CatLib.TensorCategory (globalDim)
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# Double braidings exchange the two rotations

In a spherical fusion category let `φ` carry a block `U` past `W`. The traces of the backward
rotations of `Hom(X, W)` by `U`, weighted over the simple objects `X` of the centre by the double
braidings with an object `Y` of the centre, sum to the dimension of the category times the trace
of the forward rotation of `Hom(Yᘁ, U)` by `W`. On an induced object the crossings with `U` and
with `Y` are one crossing with `U ⊗ Y`, which passes through the unit.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace CatLib.FusionCategory.Center
open CategoryTheory.Center

universe w v u

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalStructure C]

/-- The double braiding with `Y`, closed up on `Y`. -/
def monodromyLoop (Y Z : C) : Z ⟶ Z :=
  rightPartialTrace Y ((β_ Z Y).hom ≫ (β_ Y Z).hom)

/-- The closed double braiding is natural. -/
theorem monodromyLoop_naturality (Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    monodromyLoop Y Z ≫ f = f ≫ monodromyLoop Y Z' := by
  have h₁ := rightPartialTrace_naturality (𝟙 Z) ((β_ Z Y).hom ≫ (β_ Y Z).hom) f
  have h₂ := rightPartialTrace_naturality f ((β_ Z' Y).hom ≫ (β_ Y Z').hom) (𝟙 Z')
  simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at h₁ h₂
  rw [monodromyLoop, monodromyLoop, ← h₁, ← h₂]
  simp

end Loop

section Unit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

variable (k) in
/-- The rotation of the morphisms from the unit to `U ⊗ Y` in which `W` is carried past `Y` by its
half-braiding and past `U` by `φ`, and is closed up. -/
def unitRotation (Y : Center C) {U W : C} (φ : U ⊗ W ⟶ W ⊗ U) :
    Module.End k (𝟙_ C ⟶ U ⊗ Y.1) where
  toFun g := leftPartialTrace W ((ρ_ W).hom ≫ (λ_ W).inv ≫ g ▷ W ≫ (α_ U Y.1 W).hom ≫
    U ◁ (Y.2.β W).hom ≫ (α_ U W Y.1).inv ≫ φ ▷ Y.1 ≫ (α_ W U Y.1).hom)
  map_add' f g := by simp [leftPartialTrace]
  map_smul' r f := by simp [leftPartialTrace]

/-- Morphisms out of a dual as morphisms out of the unit. -/
def dualHomEquiv (Y U : C) : ((Yᘁ : C) ⟶ U) ≃ₗ[k] (𝟙_ C ⟶ U ⊗ Y) where
  toFun f := pivotalCoevaluation Y ≫ f ▷ Y
  map_add' f g := by simp
  map_smul' r f := by simp
  invFun g := (λ_ _).inv ≫ g ▷ (Yᘁ : C) ≫ (α_ U Y _).hom ≫ U ◁ pivotalEvaluation Y ≫ (ρ_ U).hom
  left_inv f := by
    calc
      _ = 𝟙 _ ⊗≫ pivotalCoevaluation Y ▷ (Yᘁ : C) ⊗≫
          (f ▷ (Y ⊗ (Yᘁ : C)) ≫ U ◁ pivotalEvaluation Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ (Yᘁ : C) ((Yᘁ)ᘁ : C) ▷ (Yᘁ : C) ⊗≫ (Yᘁ : C) ◁
          ((ChosenPivotal.pivotalIso Y).inv ≫ (ChosenPivotal.pivotalIso Y).hom) ▷ (Yᘁ : C)
            ⊗≫ (Yᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ)ᘁ : C)) ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, pivotalCoevaluation, pivotalEvaluation]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ (Yᘁ : C) ((Yᘁ)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (Yᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ)ᘁ : C)) ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
      _ = f := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  right_inv g := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ pivotalCoevaluation Y ≫ g ▷ ((Yᘁ : C) ⊗ Y)) ⊗≫
          U ◁ pivotalEvaluation Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = g ⊗≫ U ◁ (Y ◁ η_ (Yᘁ : C) ((Yᘁ)ᘁ : C) ⊗≫
          ((Y ⊗ (Yᘁ : C)) ◁ (ChosenPivotal.pivotalIso Y).inv ≫
            ((ChosenPivotal.pivotalIso Y).hom ▷ (Yᘁ : C) ≫
              ε_ (Yᘁ : C) ((Yᘁ)ᘁ : C)) ▷ Y)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, pivotalCoevaluation, pivotalEvaluation]; monoidal
      _ = g ⊗≫ U ◁ ((Y ◁ η_ (Yᘁ : C) ((Yᘁ)ᘁ : C) ≫
          (ChosenPivotal.pivotalIso Y).hom ▷ ((Yᘁ : C) ⊗ ((Yᘁ)ᘁ : C))) ⊗≫
          ε_ (Yᘁ : C) ((Yᘁ)ᘁ : C) ▷ ((Yᘁ)ᘁ : C) ⊗≫ (ChosenPivotal.pivotalIso Y).inv) ⊗≫
            𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = g ⊗≫ U ◁ ((ChosenPivotal.pivotalIso Y).hom ⊗≫
          (((Yᘁ)ᘁ : C) ◁ η_ (Yᘁ : C) ((Yᘁ)ᘁ : C) ⊗≫
            ε_ (Yᘁ : C) ((Yᘁ)ᘁ : C) ▷ ((Yᘁ)ᘁ : C)) ⊗≫
          (ChosenPivotal.pivotalIso Y).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = g ⊗≫ U ◁ ((ChosenPivotal.pivotalIso Y).hom ≫
          (ChosenPivotal.pivotalIso Y).inv) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = g := by rw [Iso.hom_inv_id]; monoidal

end Unit

section Dual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The rotation of the morphisms from the unit, at a morphism that is made from one out of an
object `Z` by a state of `Z ⊗ Y` commuting with the half-braidings. -/
theorem unitRotation_comp_whiskerRight (Z Y : Center C) (η : 𝟙_ C ⟶ Z.1 ⊗ Y.1)
    {U W : C} (φ : U ⊗ W ⟶ W ⊗ U)
    (hc : η ▷ W ≫ (α_ Z.1 Y.1 W).hom ≫ Z.1 ◁ (Y.2.β W).hom ≫ (α_ Z.1 W Y.1).inv ≫
        (Z.2.β W).hom ▷ Y.1 ≫ (α_ W Z.1 Y.1).hom = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ η)
    (f : Z.1 ⟶ U) :
    unitRotation k Y φ (η ≫ f ▷ Y.1) = η ≫ blockForward k Z φ f ▷ Y.1 := by
  have hη : η ▷ W ≫ (α_ Z.1 Y.1 W).hom ≫ Z.1 ◁ (Y.2.β W).hom =
      (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ η ≫ (α_ W Z.1 Y.1).inv ≫
        (Z.2.β W).inv ▷ Y.1 ≫ (α_ Z.1 W Y.1).hom := by
    rw [← reassoc_of% hc]
    simp
  change leftPartialTrace W ((ρ_ W).hom ≫ (λ_ W).inv ≫ (η ≫ f ▷ Y.1) ▷ W ≫ _) =
    η ≫ leftPartialTrace W ((Z.2.β W).inv ≫ f ▷ W ≫ φ) ▷ Y.1
  have hn := leftPartialTrace_naturality η ((α_ W Z.1 Y.1).inv ≫
    ((Z.2.β W).inv ≫ f ▷ W ≫ φ) ▷ Y.1 ≫ (α_ W U Y.1).hom) (𝟙 (U ⊗ Y.1))
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at hn
  rw [← leftPartialTrace_whiskerRight, ← hn]
  congr 1
  have hx : f ▷ Y.1 ▷ W ≫ (α_ U Y.1 W).hom ≫ U ◁ (Y.2.β W).hom =
      (α_ Z.1 Y.1 W).hom ≫ Z.1 ◁ (Y.2.β W).hom ≫ f ▷ (W ⊗ Y.1) := by
    rw [whisker_exchange]; simp
  simp only [comp_whiskerRight, Category.assoc, reassoc_of% hx, reassoc_of% hη]
  simp

/-- The rotation of the morphisms from the unit to `U ⊗ Y` is the forward rotation by `W` of the
morphisms from the dual of `Y` to `U`. -/
theorem trace_unitRotation (Y : Center C) {U W : C} (φ : U ⊗ W ⟶ W ⊗ U) :
    LinearMap.trace k _ (unitRotation k Y φ) =
      LinearMap.trace k _ (blockForward k (Yᘁ) φ) := by
  rw [← LinearMap.trace_conj' (blockForward k (Yᘁ) φ) (dualHomEquiv Y.1 U)]
  congr 1
  refine LinearMap.ext fun g => ?_
  obtain ⟨f, rfl⟩ := (dualHomEquiv (k := k) Y.1 U).surjective g
  refine Eq.trans ?_ (congrArg (fun x => dualHomEquiv (k := k) Y.1 U (blockForward k (Yᘁ) φ x))
    ((dualHomEquiv (k := k) Y.1 U).symm_apply_apply f)).symm
  have h := (pivotalCoevaluation Y).comm W
  simp only [tensor_β, tensorUnit_β, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom] at h
  exact unitRotation_comp_whiskerRight (Yᘁ) Y (pivotalCoevaluation Y.1) φ
    (h.trans (Category.assoc _ _ _)) f

end Dual

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalStructure C] [TraceSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (Center C)]

/-- The backward rotations of `Hom(X, W)` by `U`, weighted over the simple objects `X` of the
centre by the double braidings with `Y`, sum to the dimension of the category times the forward
rotation of `Hom(Yᘁ, U)` by `W`. -/
theorem sum_hopfLinkScalar_mul_trace_blockBackward [Fintype (SimpleClass (Center C))]
    (Y : Center C) {U W : C} (φ : U ⊗ W ⟶ W ⊗ U) :
    ∑ X : SimpleClass (Center C),
        hopfLinkScalar k X.rep Y * LinearMap.trace k _ (blockBackward k X.rep φ) =
      globalDim k C * LinearMap.trace k _ (blockForward k (Yᘁ) φ) := by
  classical
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.schur k (C := C)
  have hs := isSplittingFamily_simpleRep k (C := C)
  have := IsMultifusionCategory.schur k (C := (Center C))
  have hZ := isSplittingFamily_simpleRep k (C := Center C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h]))
  obtain ⟨u, e, hu, hI⟩ := exists_isInduced_rep (k := k) (C := C)
  obtain ⟨I, inc, prj, H⟩ := hI W
  have hδ := fun j : SimpleClass C => rightQuantumTrace_pivotalIso_inv (k := k) j.rep
  have hu' : qdim k u.rep • quantumTraceToDoubleDual (ChosenPivotal.pivotalIso u.rep).hom =
      𝟙 (𝟙_ C) := by
    rw [hu, one_smul]; exact (catDim_congr e).trans catDim_unit
  let E := H.homEquiv h1 hδ hu'
  let G : I ⟶ I := (E I).symm (blockCorotation k I φ inc)
  have hG : inc ≫ G.f = blockCorotation k I φ inc := (E I).apply_symm_apply _
  let ω := monodromyLoop Y I
  have hL : ∀ X : Center C, LinearMap.trace k _ (blockBackward k X φ) =
      LinearMap.trace k _ (Linear.rightComp k X G) := fun X => by
    rw [hs.trace_eq_trace_of_adjoint (fun j => qdim_simple_ne_zero j.rep)
      (blockBackward k X φ) (blockCorotation k X φ) (catTrace_blockBackward_comp X φ),
      ← hZ.trace_leftComp_eq_trace_rightComp (fun j => qdim_simple_ne_zero j.rep),
      ← LinearMap.trace_conj' (Linear.leftComp k X G) (E X)]
    congr 1
    refine LinearMap.ext fun g => ?_
    obtain ⟨f, rfl⟩ := (E X).surjective g
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change blockCorotation k X φ (inc ≫ f.f) = inc ≫ G.f ≫ f.f
    rw [blockCorotation_naturality, ← Category.assoc, hG]
  have hterm : ∀ X : SimpleClass (Center C),
      hopfLinkScalar k X.rep Y * LinearMap.trace k _ (blockBackward k X.rep φ) =
        qdim k X.rep * LinearMap.trace k _ (Linear.rightComp k X.rep (G ≫ ω)) := fun X => by
    obtain ⟨c, hc⟩ := hZ.exists_smul X (monodromyLoop Y X.rep)
    have hH : hopfLinkScalar k X.rep Y = c * qdim k X.rep := by
      rw [hopfLinkScalar, catTrace_tensor_eq]
      change endScalar k (ChosenPivotal.leftTrace (monodromyLoop Y X.rep)) = _
      rw [hc, ChosenPivotal.leftTrace_smul, endScalar_smul, catTrace_id]
      rfl
    have hR : Linear.rightComp k X.rep (G ≫ ω) = c • Linear.rightComp k X.rep G :=
      LinearMap.ext fun f => by
        change f ≫ G ≫ ω = c • (f ≫ G)
        rw [← Category.assoc, ← monodromyLoop_naturality, hc, Linear.smul_comp, Category.id_comp]
    rw [hH, hL, hR, map_smul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun X _ => hterm X, hZ.sum_qdim_mul_trace_rightComp,
    ← trace_unitRotation]
  have hC : endScalar k (ChosenPivotal.leftTrace (G ≫ ω)) = endScalar k (ChosenPivotal.leftTrace (G ≫ ω).f) := by
    refine HasScalarEnd.endScalar_eq_iff.2 (Center.Hom.ext ?_)
    change ChosenPivotal.leftTrace (G ≫ ω).f = _
    exact (HasScalarEnd.smul_id _).symm
  rw [hC, H.endScalar_catTrace, globalDim_eq_sum_qdim_sq]
  simp only [sq]
  congr 1
  let A : I.1 ⊗ Y.1 ⟶ W ⊗ Y.1 := (I.2.β Y.1).hom ≫ Y.1 ◁ prj ≫ (Y.2.β W).hom
  have hω : ω.f ≫ prj = rightPartialTrace Y.1 A := by
    have hω0 : ω.f = rightPartialTrace Y.1 ((I.2.β Y.1).hom ≫ (Y.2.β I.1).hom) := by
      simp [ω, monodromyLoop, rightPartialTrace, pivotalEvaluation]
      rfl
    rw [hω0]
    have h := rightPartialTrace_naturality (𝟙 I.1) ((I.2.β Y.1).hom ≫ (Y.2.β I.1).hom) prj
    simp only [id_whiskerRight, Category.id_comp, Category.assoc] at h
    rw [← h]
    simp [A]
  let h₀ : U ⊗ W ⟶ U ⊗ I.1 := φ ≫ inc ▷ U ≫ (I.2.β U).hom
  let T : (U ⊗ Y.1) ⊗ W ⟶ W ⊗ (U ⊗ Y.1) := (α_ U Y.1 W).hom ≫ U ◁ (Y.2.β W).hom ≫
    (α_ U W Y.1).inv ≫ φ ▷ Y.1 ≫ (α_ W U Y.1).hom
  let a : U ⊗ (W ⊗ Y.1) ⟶ W ⊗ (U ⊗ Y.1) :=
    (α_ U W Y.1).inv ≫ φ ▷ Y.1 ≫ (α_ W U Y.1).hom
  let c : (U ⊗ Y.1) ⊗ W ⟶ U ⊗ (W ⊗ Y.1) := (α_ U Y.1 W).hom ≫ U ◁ (Y.2.β W).hom
  calc
    endScalar k (ChosenPivotal.leftTrace (inc ≫ (G ≫ ω).f ≫ prj))
      = endScalar k (ChosenPivotal.leftTrace (a ≫ unitSwap hs e W (U ⊗ Y.1) ≫ c)) := by
        congr 1
        calc
          ChosenPivotal.leftTrace (inc ≫ (G ≫ ω).f ≫ prj)
            = ChosenPivotal.leftTrace (leftPartialTrace U h₀ ▷ Y.1 ≫ A) := by
              rw [comp_f, Category.assoc, reassoc_of% hG, hω]
              rw [catTrace_tensor_eq (leftPartialTrace U h₀ ▷ Y.1 ≫ A)]
              congr 1
              have h := rightPartialTrace_naturality (leftPartialTrace U h₀) A (𝟙 W)
              simp only [id_whiskerRight, Category.comp_id] at h
              rw [h]; rfl
          _ = ChosenPivotal.leftTrace ((α_ U W Y.1).inv ≫ h₀ ▷ Y.1 ≫ (α_ U I.1 Y.1).hom ≫ U ◁ A) := by
              rw [ChosenPivotal.trace_eq, ChosenPivotal.trace_eq]
              conv_rhs => rw [rightCatTrace_tensor_eq]
              congr 1
              have h := leftPartialTrace_naturality (𝟙 (W ⊗ Y.1))
                ((α_ U W Y.1).inv ≫ h₀ ▷ Y.1 ≫ (α_ U I.1 Y.1).hom) A
              simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc] at h
              rw [h, leftPartialTrace_whiskerRight]
          _ = _ := by
              congr 1
              rw [← H.braiding (U ⊗ Y.1), I.2.monoidal]
              simp only [h₀, A, a, c]
              monoidal
    _ = ∑ b, endScalar k (ChosenPivotal.leftTrace (a ≫
          crossUnit W (e.inv ≫ hs.incl (U ⊗ Y.1) u b) (hs.proj (U ⊗ Y.1) u b ≫ e.hom) ≫ c)) := by
        simp only [unitSwap, Preadditive.sum_comp, Preadditive.comp_sum, endScalar_catTrace_sum]
    _ = LinearMap.trace k _ (unitRotation k Y φ) := by
        let e' : (𝟙_ C ⟶ U ⊗ Y.1) ≃ₗ[k] (u.rep ⟶ U ⊗ Y.1) := Linear.homCongr k e.symm (Iso.refl _)
        rw [← LinearMap.trace_conj' (unitRotation k Y φ) e', hs.trace_eq_sum_incl_proj]
        refine Finset.sum_congr rfl fun b _ => ?_
        set g := e.inv ≫ hs.incl (U ⊗ Y.1) u b
        set p := hs.proj (U ⊗ Y.1) u b
        have hm : endScalar k ((e'.conj (unitRotation k Y φ)) (hs.incl (U ⊗ Y.1) u b) ≫ p) =
            endScalar k (unitRotation k Y φ g ≫ p ≫ e.hom) := by
          rw [LinearEquiv.conj_apply_apply]
          simp only [e', Linear.homCongr_apply, Linear.homCongr_symm_apply, Iso.refl_hom,
            Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Category.comp_id]
          refine HasScalarEnd.endScalar_eq_iff.2 ?_
          have := congrArg (fun m => e.hom ≫ m ≫ e.inv) (HasScalarEnd.smul_id (k := k)
            (unitRotation k Y φ g ≫ p ≫ e.hom))
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc,
            Iso.hom_inv_id, Category.comp_id] at this
          exact (Category.assoc _ _ _).trans this.symm
        rw [hm]
        congr 1
        calc
          ChosenPivotal.leftTrace (a ≫ crossUnit W g (p ≫ e.hom) ≫ c)
            = ChosenPivotal.leftTrace ((λ_ W).inv ≫ g ▷ W ≫ T ≫ W ◁ (p ≫ e.hom) ≫ (ρ_ W).hom) := by
              simp only [crossUnit, Category.assoc]
              rw [← Category.assoc a, ← Category.assoc (a ≫ _),
                ChosenPivotal.leftTrace_comp_comm]
              simp [T, a, c]
          _ = unitRotation k Y φ g ≫ p ≫ e.hom := by
              rw [ChosenPivotal.trace_eq, rightCatTrace_eq_leftPartialTrace]
              have h := leftPartialTrace_naturality (𝟙 (𝟙_ C))
                ((ρ_ W).hom ≫ (λ_ W).inv ≫ g ▷ W ≫ T) (p ≫ e.hom)
              simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc] at h
              simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
              exact h

end CatLib.FusionCategory.Center
