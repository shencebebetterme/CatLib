/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:32:00 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryMultiplierGauge
public import CatLib.Models.GradedVec.Scalar.PositiveTwist

/-! # Sharp unitarization criterion for diagonal tensorators (R733)

The norm obstruction of the lattice example is sufficient on every
abelian grading group. The new tensorator is the phase of the old one.
The comparison acts on a homogeneous summand by a positive real scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology.GradedTwist
open CategoryTheory MonoidalCategory CatLib.TensorCategory.VecG groupCohomology
open MultiplierGauge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {G : Type*} [Group G] (ω : associatorCocycles G ℂˣ)

local notation "V" => CatLib.TensorCategory.VecG ℂ ω
local notation "R" => relabel (ω := ω) ω

/-- The tensor constraint of the identity on graded matrices is a multiplier. -/
def Coherent (ψ : G → G → ℂˣ) : Prop :=
  ∀ a b c, ω.val a b c * ψ b c * ψ a (b*c) = ω.val a b c * ψ a b * ψ (a*b) c

theorem coherent_iff (ψ : G → G → ℂˣ) :
    Coherent ω ψ ↔ ∀ x y z, ψ x y * ψ (x*y) z = ψ y z * ψ x (y*z) := by
  simp only [Coherent, mul_assoc, mul_right_inj]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm

/-- An arbitrary degree-wise rescaling. -/
def rescale (c : G → ℂˣ) : R ≅ R :=
  NatIso.ofComponents
    (fun X => monoIso (Equiv.refl X.ι) (fun _ => rfl) (fun i => c (X.deg i)))
    (fun {X Y} f => by
      apply hom_ext
      intro i j
      rw [monoIso_hom,monoIso_hom,mat_comp_mono,mat_mono_comp]
      change mat f i j * (c (Y.deg j) : ℂ) = (c (X.deg i) : ℂ) * mat f i j
      by_cases e : X.deg i = Y.deg j
      · rw [e, mul_comm]
      · rw [mat_eq_zero f e, zero_mul, mul_zero])

theorem rescale_app (c : G → ℂˣ) (X : V) :
    (rescale ω c).hom.app X =
      (monoIso (X := relabelObj ω X) (Y := relabelObj ω X)
        (Equiv.refl X.ι) (fun _ => rfl) (fun i => c (X.deg i))).hom := rfl

variable {ω} {ψ χ : G → G → ℂˣ}

theorem rescale_isMonoidal (h : Coherent ω ψ) (t : Coherent ω χ)
    (c : G → ℂˣ) (e : ∀ a b, ψ a b * c (a*b) = c a * c b * χ a b) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ (rescale ω c).hom
      (relabelMonoidal ψ h).toLaxMonoidal (relabelMonoidal χ t).toLaxMonoidal := by
  refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ (rescale ω c).hom
    (relabelMonoidal ψ h).toLaxMonoidal (relabelMonoidal χ t).toLaxMonoidal ?_ ?_
  · change (unitComparison (ω := ω) (ω' := ω) ψ).hom ≫
      (rescale ω c).hom.app (𝟙_ V) = (unitComparison χ).hom
    rw [rescale_app, unitComparison_hom, monoIso_hom, unitComparison_hom, mono_comp_mono]
    refine mono_congr (fun _ => rfl) fun _ => ?_
    have a := e 1 1
    rw [one_mul, mul_assoc, mul_comm (ψ 1 1), mul_right_inj] at a
    have hu : (ψ 1 1)⁻¹ * c 1 = (χ 1 1)⁻¹ := by
      rw [a, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact congrArg Units.val hu
  · intro X Y
    change (tensorator (ω' := ω) ψ X Y).hom ≫ (rescale ω c).hom.app (X ⊗ Y) =
      ((rescale ω c).hom.app X ⊗ₘ (rescale ω c).hom.app Y) ≫ (tensorator χ X Y).hom
    rw [rescale_app, rescale_app, rescale_app, tensorator_hom, tensorator_hom, monoIso_hom, monoIso_hom, monoIso_hom,
      tensorHom_mono, mono_comp_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) fun p =>
      congrArg Units.val (e (X.deg p.1) (Y.deg p.2))

theorem adjoint_diagonal {X Y : V} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → ℂˣ) (hs : ∀ i, ‖(s i : ℂ)‖ = 1) :
    adjoint (monoIso e he s).hom = (monoIso e he s).inv := by
  rw [monoIso_hom, monoIso_inv, adjoint_mono]
  exact mono_congr (fun _ => rfl) fun i => star_val_eq_inv (hs _)

theorem unitary (h : Coherent ω ψ) (u : ∀ a b, ‖(ψ a b : ℂ)‖ = 1) :
    letI := relabelMonoidal ψ h
    CatLib.Unitary.IsUnitary R := by
  let := relabelMonoidal ψ h
  refine ⟨fun _ => rfl,?_,fun X Y => ?_⟩
  · change adjoint (unitComparison (ω := ω) (ω' := ω) ψ).hom = (unitComparison ψ).inv
    unfold unitComparison
    apply adjoint_diagonal
    intro i
    simp [u]
  · change adjoint (tensorator (ω' := ω) ψ X Y).hom = (tensorator ψ X Y).inv
    unfold tensorator
    exact adjoint_diagonal _ _ _ fun _ => u _ _

section Abelian
variable {H : Type*} [CommGroup H] {w : associatorCocycles H ℂˣ} {ξ : H → H → ℂˣ}

/-- The obstruction is precisely the nonsymmetric part of the absolute
value. The witness is additive, complex linear and an equivalence. -/
theorem unitarizable_iff (h : Coherent w ξ) :
    (∃ (F : CatLib.TensorCategory.VecG ℂ w ⥤ CatLib.TensorCategory.VecG ℂ w) (_ : F.Monoidal)
        (i : relabel w ≅ F), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
        CatLib.Unitary.IsUnitary F ∧
        (letI := relabelMonoidal ξ h; NatTrans.IsMonoidal i.hom)) ↔
      ∀ a b, ‖(ξ a b : ℂ)‖ = ‖(ξ b a : ℂ)‖ := by
  constructor
  · rintro ⟨F,m,i,_,_,_,u,t⟩
    exact norm_symm_of_iso_isUnitaryMonoidalFunctor ξ h F u i t
  · intro s
    have a := (coherent_iff w ξ).mp h
    obtain ⟨c,_,t⟩ := exists_positive_gauge ξ a s
    let φ (x y : H) := phase (ξ x y)
    have hp : Coherent w φ := (coherent_iff w φ).mpr (phase_cocycle ξ a)
    exact ⟨relabel w,relabelMonoidal φ hp,rescale w c,inferInstance,inferInstance,inferInstance,
      unitary hp (fun _ _ => norm_phase _),rescale_isMonoidal h hp c t⟩

end Abelian
end CatLib.QuantumTopology.GradedTwist
