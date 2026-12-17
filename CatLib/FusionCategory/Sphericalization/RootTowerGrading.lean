/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:25:05 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootTowerInclusion
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.EssentialImage

/-! # The faithful cyclic gradings of the root tower

On the cover of index `M = N * k`, the `N`-th power of the canonical slope is a
faithful grading by the `k`-th roots of unity. Its neutral component is the
essential image of the cover of index `N`. In particular the slope filtration
on a power-of-two cover recovers all earlier stages of the tower.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open QuarterCover (phase phase_lift)
open scoped CatLib.BalancedCover.Cover
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {C}

/-- Every intertwiner commutes with every positive or zero power of the phase. -/
theorem intertwine_phase_pow {A B : Cover C M} (f : A ⟶ B) (m : ℕ) :
    f.1 ≫ (End.of (phase B.lift) ^ m).asHom =
      (End.of (phase A.lift) ^ m).asHom ≫ f.1 := by
  induction m with
  | zero => simp; exact Category.comp_id f.1
  | succ m ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, ← Category.assoc]
    have e := (hom_iff (A := A) (B := B) _).mp f.2
    change (f.1 ≫ phase B.lift) ≫ _ = (phase A.lift ≫ _) ≫ _
    rw [e, Category.assoc, ih, Category.assoc]

/-- The phase-order cutoff characterizes the essential image on arbitrary objects. -/
theorem essImage_iff_phase_order (h : N ∣ M) (A : Cover C M) :
    (inclusion C h).essImage A ↔ End.of (phase A.lift) ^ (2 * N) = 1 := by
  constructor
  · rintro ⟨B,⟨e⟩⟩
    apply End.ext
    apply (cancel_epi ((forget C M).mapIso e).hom).mp
    have p := intertwine_phase_pow e.hom (2 * N)
    change e.hom.1 ≫ _ = (End.of (phase B.lift) ^ (2 * N)).asHom ≫ e.hom.1 at p
    rw [B.order] at p
    exact p.trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  · intro ha
    exact ⟨⟨A.obj,A.lift,ha⟩,⟨Iso.refl _⟩⟩

/-- The canonical slope is the inverse square of the scalar phase. -/
theorem slope_of_phase (i : SimpleClass (Cover C M)) (z : rootsOfUnity (2 * M) ℂ)
    (hz : phase i.rep.lift = z.val.val • 𝟙 i.rep.obj) :
    pivotalSlope ℂ (pivotal C M) i = (z.val.val ^ 2)⁻¹ := by
  let := simple_underlying i.rep
  apply ratio_of_component _ i.rep _ z.val.ne_zero
  change i.rep.lift.hom = _
  rw [← phase_lift, hz, Linear.smul_comp, Category.id_comp]

theorem slope_uniform (z : rootsOfUnity (2 * M) ℂ) (X : C) [Simple X] :
    pivotalSlope ℂ (pivotal C M) (SimpleClass.of (uniform z X)) = (z.val.val ^ 2)⁻¹ := by
  let p := pivotal C M
  have iso {A B : Cover C M} (e : A ≅ B) : pivotalDimension ℂ p A = pivotalDimension ℂ p B :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C M)).symm (pivotalDimension_iso p e)
  let e := SimpleClass.repOfIso (uniform z X)
  change pivotalSlope ℂ p _ = _
  rw [pivotalSlope, iso e, ← iso (dualIso e)]
  let : Simple (uniform z X).obj := inferInstanceAs (Simple X)
  exact ratio_of_component p _ _ z.val.ne_zero (uniform_component z X)

/-- A simple comes from the smaller cover exactly at the corresponding slope cutoff. -/
theorem essImage_rep_iff (h : N ∣ M) (i : SimpleClass (Cover C M)) :
    (inclusion C h).essImage i.rep ↔ pivotalSlope ℂ (pivotal C M) i ^ N = 1 := by
  obtain ⟨z,hz⟩ := exists_phase i.rep
  rw [essImage_iff_phase_order, slope_of_phase i z hz, inv_pow, inv_eq_one, ← pow_mul, hz]
  change (z.val.val • (1 : End i.rep.obj)) ^ (2 * N) = 1 ↔ _
  rw [smul_pow, one_pow]
  constructor
  · intro e
    let := simple_underlying i.rep
    exact smul_left_injective ℂ (id_nonzero i.rep.obj)
      ((congrArg End.asHom e).trans (one_smul ℂ (𝟙 i.rep.obj)).symm)
  · intro e
    rw [e, one_smul]

/-- The essential image consists of all objects supported on the slope kernel. -/
theorem essImage_iff_slope (h : N ∣ M) (A : Cover C M) :
    (inclusion C h).essImage A ↔ ∀ i : SimpleClass (Cover C M),
      (∃ f : i.rep ⟶ A, f ≠ 0) → pivotalSlope ℂ (pivotal C M) i ^ N = 1 := by
  rw [← FusionImage.property ℂ (inclusion C h) (Functor.FullyFaithful.ofFullyFaithful _)]
  exact forall_congr' fun i => imp_congr_right fun _ => essImage_rep_iff h i

variable (C) {k : ℕ} [NeZero k] (hk : M = N * k)

/-- Grading of a higher stage by the quotient of the root orders. -/
def grading : FusionGrading ℂ (Cover C M) (rootsOfUnity k ℂ) where
  degree i := rootsOfUnity.mkOfPowEq (pivotalSlope ℂ (pivotal C M) i ^ N)
    (by rw [← pow_mul, ← hk, canonical_bound])
  mul_degree i j l hn := by
    obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff ℂ i j l).mp hn
    apply Subtype.ext
    apply Units.ext
    change pivotalSlope ℂ (pivotal C M) l ^ N =
      pivotalSlope ℂ (pivotal C M) i ^ N * pivotalSlope ℂ (pivotal C M) j ^ N
    rw [pivotalSlope_tensor ℂ _ _ _ _ hf, mul_pow]

/-- All degrees already occur among lifts of the tensor unit. -/
theorem grading_faithful : (grading C hk).IsFaithful := by
  intro w
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (w.val.val)⁻¹ (NeZero.pos (2*N))
  have hp : a ^ (2 * M) = 1 := by
    rw [hk, ← mul_assoc, pow_mul, ha, inv_pow, (mem_rootsOfUnity' ..).mp w.property, inv_one]
  let z := rootsOfUnity.mkOfPowEq a hp
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  refine ⟨SimpleClass.of (uniform z (𝟙_ C)), Subtype.ext (Units.ext ?_)⟩
  change pivotalSlope ℂ (pivotal C M) (SimpleClass.of (uniform z (𝟙_ C))) ^ N = w.val.val
  rw [slope_uniform, inv_pow, ← pow_mul, show z.val.val ^ (2*N) = _ from ha, inv_inv]

/-- Equality of object properties, including non-simple objects. -/
theorem grading_neutral :
    FusionGrading.component ℂ _ (grading C hk) 1 =
      (inclusion C (show N ∣ M from ⟨k,hk⟩)).essImage := by
  funext A
  apply propext
  rw [essImage_iff_slope]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  exact ⟨fun e => congrArg (fun z : rootsOfUnity k ℂ => z.val.val) e,
    fun e => Subtype.ext (Units.ext e)⟩

end CatLib.RootCover
