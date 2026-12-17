/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedUnitAlgebra
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Center.TraceDecomposition
public import CatLib.FusionCategory.Dimension.GaloisDimension

/-! # The formal codegrees on the simple constituents of the induced unit

Each dual-invariant character has a transfer idempotent. On a
multiplicity-free induced unit these idempotents pick out disjoint
constituents. When their number equals the rank they exhaust it.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
namespace CatLib.InducedUnit
open CatLib.CharacterProjector
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  {ι : Type*} [Fintype ι]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Distinct characters give orthogonal idempotents. -/
private theorem orthogonal_projectors (p : PivotalStructure C)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep)
    (χ ψ : GrothendieckRing C →+* ℂ)
    (χd : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep))
    (ψd : ∀ i : SimpleClass C, ψ (GrothendieckRing.of (i.repᘁ : C)) = ψ (GrothendieckRing.of i.rep))
    (j : SimpleClass C) (distinct : χ (GrothendieckRing.of j.rep) ≠ ψ (GrothendieckRing.of j.rep)) :
    projector p χ ≫ projector p ψ = 0 := by
  let T := transferEnd ℂ p j.rep
  have action (ρ : GrothendieckRing C →+* ℂ)
      (hρ : ∀ i : SimpleClass C, ρ (GrothendieckRing.of (i.repᘁ : C)) = ρ (GrothendieckRing.of i.rep)) :
      projector p ρ ≫ T = ρ (GrothendieckRing.of j.rep) • projector p ρ := by
    rw [projector, Linear.smul_comp, transferSum_comp p ρ hρ, smul_comm]
  let X := projector p χ ≫ projector p ψ
  have eq : χ (GrothendieckRing.of j.rep) • X = ψ (GrothendieckRing.of j.rep) • X := by
    calc
      _ = (projector p χ ≫ T) ≫ projector p ψ := by rw [action χ χd, Linear.smul_comp]
      _ = projector p χ ≫ (projector p ψ ≫ T) := by rw [Category.assoc, endomorphisms_commute p comm T]
      _ = _ := by rw [action ψ ψd, Linear.comp_smul]
  have zero : (χ (GrothendieckRing.of j.rep) - ψ (GrothendieckRing.of j.rep)) • X = 0 := by
    rw [sub_smul, eq, sub_self]
  exact (smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr distinct)

/-- A nonzero functional on the underlying object on which every transfer
operator acts through the given Grothendieck-ring character. -/
def HasTransferCharacter (p : PivotalStructure C) (Z : Center C) (χ : GrothendieckRing C →+* ℂ) : Prop :=
  ∃ f : Z.1 ⟶ 𝟙_ C, f ≠ 0 ∧ ∀ X : C, transfer p X Z f = χ (GrothendieckRing.of X) • f

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- The central induction adjunction carries a simultaneous transfer eigenline
to the corresponding eigenfunctional on the underlying object. -/
theorem transferCharacter_of_eigenline (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℂ)
    {Z : Center C} (s : Z ⟶ centralInductionObj ℂ (𝟙_ C)) (ns : s ≠ 0)
    (simple : ∀ i : SimpleClass C, s ≫ transferEnd ℂ p i.rep = χ (GrothendieckRing.of i.rep) • s) :
    HasTransferCharacter p Z χ := by
  classical
  let a := (inductionAdjunction (C := C) ℂ).2
  let E := adjointHomLinearEquiv ℂ a Z (𝟙_ C)
  have eigen (X : C) : s ≫ transferEnd ℂ p X = χ (GrothendieckRing.of X) • s := by
    have val : χ (GrothendieckRing.of X) = ∑ i : SimpleClass C,
        (Module.finrank ℂ (i.rep ⟶ X) : ℂ) * χ (GrothendieckRing.of i.rep) := by
      conv_lhs => rw [GrothendieckRing.of_eq_sum_simples ℂ X]
      simp [zsmul_eq_mul]
    rw [transferEnd_sum_simples, Preadditive.comp_sum, val, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Preadditive.comp_nsmul, simple, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  refine ⟨E s, fun hz => ns (E.map_eq_zero_iff.mp hz), fun X => ?_⟩
  calc
    transfer p X Z (E s) = s.f ≫ transfer p X _ (a.counit.app _) := transfer_precomp p X s _
    _ = E (s ≫ transferEnd ℂ p X) := by
      change s.f ≫ _ = (s.f ≫ (transferEnd ℂ p X).f) ≫ a.counit.app _
      rw [Category.assoc]
      exact congrArg (s.f ≫ ·) (transferEnd_counit ℂ p X).symm
    _ = _ := by rw [eigen, map_smul]

/-- A full family of distinct dual-invariant characters labels the simples
in the induced unit. Their pivotal dimensions are the global dimension
divided by their respective formal codegrees, and their transfer eigenvalues
are exactly the values of the corresponding character. -/
theorem constituents_with_transfer_of_characters (p : PivotalStructure C) (hs : p.IsSpherical)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep)
    (χ : ι → GrothendieckRing C →+* ℂ) (card : Fintype.card ι = Fintype.card (SimpleClass C))
    (dual : ∀ t (i : SimpleClass C), χ t (GrothendieckRing.of (i.repᘁ : C)) = χ t (GrothendieckRing.of i.rep))
    (distinct : ∀ i j, i ≠ j → ∃ l : SimpleClass C, χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (nz : ∀ t, codegree (χ t) ≠ 0) :
    ∃ b : ι ≃ ↥(inducedUnitSupport (C := C)), ∀ t,
      pivotalDimension ℂ p (b t).1.rep.1 =
        (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / codegree (χ t) ∧
      HasTransferCharacter p (b t).1.rep (χ t) := by
  classical
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  have Dnz : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  obtain ⟨size, mult⟩ := multiplicities p comm
  obtain ⟨n,b,⟨e⟩⟩ := inducedUnit_decomposition_of_multiplicities mult
  let B (j : Fin n) := (b j).1.rep
  let f (j : Fin n) : B j ⟶ U := biproduct.ι B j ≫ e.inv
  have nonzero (j) : f j ≠ 0 := by
    intro hf
    have h : f j ≫ (e.hom ≫ biproduct.π B j) = 𝟙 _ := by simp [f]
    rw [hf, zero_comp] at h
    exact id_nonzero _ h.symm
  have line (j) : Module.finrank ℂ (B j ⟶ U) = 1 := by
    simpa [B, U, (b j).property] using mult (b j).1
  let Q (i : ι) := projector p (χ i)
  choose R scalar using fun (i : ι) (j : Fin n) =>
    (finrank_eq_one_iff_of_nonzero' (f j) (nonzero j)).mp (line j) (f j ≫ Q i)
  have compose (i k : ι) (j) : f j ≫ (Q i ≫ Q k) = (R i j * R k j) • f j := by
    rw [← Category.assoc, ← scalar, Linear.smul_comp, ← scalar, smul_smul]
  have idem (i j) : R i j * R i j = R i j := by
    apply smul_left_injective ℂ (nonzero j)
    change (R i j * R i j) • f j = R i j • f j
    rw [← compose, show Q i ≫ Q i = Q i from projector_idempotent p (χ i) (dual i) (nz i), scalar]
  have orth (i k) (ne : i ≠ k) (j) : R i j * R k j = 0 := by
    obtain ⟨l,diff⟩ := distinct i k ne
    apply smul_left_injective ℂ (nonzero j)
    change (R i j * R k j) • f j = (0:ℂ) • f j
    rw [← compose, show Q i ≫ Q k = 0 from orthogonal_projectors p comm _ _ (dual i) (dual k) l diff,
      comp_zero]
    exact (zero_smul ℂ (f j)).symm
  have trace (i) : (∑ j, R i j * pivotalDimension ℂ p (B j).1) = D / codegree (χ i) :=
    (FusionCenter.diagonal_trace p e (Q i) (R i) (fun j => (scalar i j).symm)).symm.trans
      (projector_trace p (χ i) hs)
  have exists_one (i) : ∃ j, R i j = 1 := by
    by_contra! none
    have allzero (j) : R i j = 0 := by
      by_contra nz'
      exact none j ((mul_eq_left₀ nz').mp (idem i j))
    have z := trace i
    simp only [allzero, zero_mul, Finset.sum_const_zero] at z
    exact div_ne_zero Dnz (nz i) z.symm
  choose slot one using exists_one
  have inj : Function.Injective slot := by
    intro i k eq
    by_contra ne
    have z := orth i k ne (slot i)
    rw [one i, eq, one k, one_mul] at z
    exact one_ne_zero z
  have size' : Fintype.card ι = Fintype.card (Fin n) := by
    calc
      _ = (inducedUnitSupport (C := C)).card := card.trans size.symm
      _ = _ := by simpa only [Fintype.card_coe] using (Fintype.card_congr b).symm
  let v : ι ≃ Fin n := Equiv.ofBijective slot ((Fintype.bijective_iff_injective_and_card slot).mpr ⟨inj,size'⟩)
  refine ⟨v.trans b, ?_⟩
  intro i
  constructor
  swap
  · have fixed : f (slot i) ≫ projector p (χ i) = f (slot i) :=
      (scalar i (slot i)).symm.trans (by rw [one i, one_smul])
    apply transferCharacter_of_eigenline p (χ i) (f (slot i)) (nonzero _)
    intro j
    calc
      _ = f (slot i) ≫ (projector p (χ i) ≫ transferEnd ℂ p j.rep) := by rw [← Category.assoc, fixed]
      _ = _ := by
        rw [projector, Linear.smul_comp, transferSum_comp p (χ i) (dual i), smul_comm,
          Linear.comp_smul, ← projector, fixed]
  change pivotalDimension ℂ p (B (slot i)).1 = _
  rw [← trace]
  symm
  rw [Finset.sum_eq_single (slot i), one i, one_mul]
  · intro j _ ne
    obtain ⟨k,rfl⟩ := v.surjective j
    have diff : i ≠ k := fun eq => ne (by subst k; rfl)
    have z := orth i k diff (slot k)
    rw [one k, mul_one] at z
    simp [show R i (v k) = 0 from z]
  · simp

/-- The dimensions of the simple constituents of the induced unit. -/
theorem constituents_of_characters (p : PivotalStructure C) (hs : p.IsSpherical)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep)
    (χ : ι → GrothendieckRing C →+* ℂ) (card : Fintype.card ι = Fintype.card (SimpleClass C))
    (dual : ∀ t (i : SimpleClass C), χ t (GrothendieckRing.of (i.repᘁ : C)) = χ t (GrothendieckRing.of i.rep))
    (distinct : ∀ i j, i ≠ j → ∃ l : SimpleClass C, χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (nz : ∀ t, codegree (χ t) ≠ 0) :
    ∃ b : ι ≃ ↥(inducedUnitSupport (C := C)), ∀ t,
      pivotalDimension ℂ p (b t).1.rep.1 =
        (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / codegree (χ t) := by
  obtain ⟨b, hb⟩ := constituents_with_transfer_of_characters p hs comm χ card dual distinct nz
  exact ⟨b, fun t => (hb t).1⟩

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- A dual-invariant character has real entries and a positive real formal
codegree. Frobenius reciprocity proves reality and the unit supplies a strictly
positive square. -/
theorem codegree_positive (χ : GrothendieckRing C →+* ℂ)
    (hdual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep)) :
    0 < (codegree χ).re ∧ (codegree χ).im = 0 := by
  let d (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  have hu : d (fusionUnitClass ℂ) = 1 := by
    dsimp only [d]
    rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
  have ch (i j) : d i * d j = ∑ k, (fusionMultiplicity ℂ i.rep j.rep k.rep : ℂ) * d k := by
    change χ _ * χ _ = _
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,d,zsmul_eq_mul]
  have real (i : SimpleClass C) : ((d i).re : ℂ) = d i := by
    let := simple_rightDual ℂ i.rep
    have eq := fusionCharacter_dual_conj d hu ch i
    apply Complex.conj_eq_iff_re.mp
    exact eq.symm.trans ((congrArg χ (GrothendieckRing.of_iso (SimpleClass.repOfIso (i.repᘁ : C)))).trans (hdual i))
  have allreal : ((∑ i, (d i).re ^ 2 : ℝ) : ℂ) = codegree χ := by
    simp [Complex.ofReal_sum, real, codegree, d]
  rw [← allreal]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨fusionUnitClass ℂ, Finset.mem_univ _, by simp [hu]⟩

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- All complex Galois conjugates of a dual-invariant formal codegree are
positive real numbers. -/
theorem codegree_galois_positive (χ : GrothendieckRing C →+* ℂ)
    (hdual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep))
    (γ : ℂ ≃+* ℂ) : 0 < (γ (codegree χ)).re ∧ (γ (codegree χ)).im = 0 := by
  let ρ := γ.toRingHom.comp χ
  have pos := codegree_positive ρ (fun i => congrArg γ (hdual i))
  simpa [codegree,ρ] using pos

end CatLib.InducedUnit
