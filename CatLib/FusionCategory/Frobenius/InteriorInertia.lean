/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:15:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralPointLift

/-! # Triviality of inertia at every interior configuration -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension

variable {J l Q : Type} [Field l] [Finite l] {P : NormalExtension (MvPolynomial J l)}
    {C : Constants P l} {D : MvPolynomial J l} (X : OpenChart C D)
    {H : Subgroup P.G} {m : ℕ} [Group Q]

theorem Bounded.on_invariants {π : C.degree.ker →* Q}
    (b : Bounded D H m π) {E : Type} [Field E] (u : P.S →+* E)
    (nz : u (algebraMap _ P.S D) ≠ 0) (g : C.degree.ker)
    (eq : ∀ s : P.S, (∀ h : π.ker, h.val.val • s = s) → u (g.val • s) = u s) :
    π g = 1 := by
  have cl : IsClosed (C.degree.ker : Set P.G) := isClosed_eq C.continuous_degree continuous_const
  have : CompactSpace C.degree.ker := isCompact_iff_compactSpace.mp cl.isCompact
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (π.ker.isClosed_of_isOpen b.op).isCompact
  have local_action (s : P.S) : IsLocallyConstant (fun h : π.ker => h • s) :=
    (P.locally s).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨a,h⟩ := conjugate_lifts local_action
    (u.comp (MulSemiringAction.toRingHom _ _ g.val)) u eq
  have kill : π (g*a.val⁻¹) = 1 := by
    apply b.unram
    refine ⟨E,inferInstance,u,nz,fun s => ?_⟩
    change u ((g.val * a.val.val⁻¹) • s) = u s
    rw [mul_smul,← show u (a.val.val • (a.val.val⁻¹ • s)) =
      u (g.val • (a.val.val⁻¹ • s)) from h _,smul_inv_smul]
  rwa [map_mul,map_inv,show π a.val = 1 from a.property,inv_one,mul_one] at kill

end Detectors

namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

namespace Frame

variable (M : Frame A K) (Y : RootFrame P)

open IntermediateField

variable (hn : (n:AlgebraicClosure l) ≠ 0) {Q : Type} [Group Q] {π : A.degree.ker →* Q}
    {T : Set P.S} {m : ℕ} {y : Form n → Kˣ}

variable {L : IntermediateField (AlgebraicClosure l) K}

variable [IsAlgClosed K]

theorem unram (a : M.field Y hn ≤ L) (pass : Through L (π.comp (M.deck Y)))
    (b : Bounded (divisor w l) Y.perm.ker m π) :
    Diagonal.Unramified (M.independent Y) hn L (π.comp (M.deck Y)) := by
  intro D d g h
  let B := D ⊓ (M.field Y hn).toSubring
  have base : Interior 𝕜 (M.x Y) B :=
    ⟨fun v => ⟨d.constants v,(M.field Y hn).algebraMap_mem _⟩,
      fun i => ⟨d.coords i,M.x_mem Y hn i⟩,fun i j ne =>
      ⟨d.inverse i j ne,(M.field Y hn).inv_mem ((M.field Y hn).sub_mem
        (M.x_mem Y hn i) (M.x_mem Y hn j))⟩⟩
  have below : B ≤ L.toSubring := fun _ z => a z.2
  obtain ⟨E,_,ψ,fix⟩ := h.restrict (show B ≤ D from inf_le_left) (le_refl L)
  obtain ⟨φ,e⟩ := extend_integral below ((algebraMap E (AlgebraicClosure E)).comp ψ)
  have int (s : P.S) : IsIntegral B (M.j s) :=
    integral_image (P := P) M.j (M.base_subring Y base.constants base.coords) s
  let u := φ.comp (M.j.codRestrict (integralClosure B K) int)
  have ev (s : P.S) (hs : M.j s ∈ L) :
      u s = algebraMap E (AlgebraicClosure E) (ψ ⟨M.j s,hs,int s⟩) :=
    e ⟨M.j s,hs,int s⟩
  let z := ordered (M.independent Y) hn g (colorPerm w)
  let v := M.deck Y z
  apply b.on_invariants u (nondegenerate Y u (M.distinct_image Y base u φ (fun _ _ => rfl))) v
  intro s hs
  have mem := M.fixed_in Y hn a pass s hs
  have mv : M.j (v.val • s) ∈ L := by
    apply M.fixed_in Y hn a pass
    intro j
    rw [← mul_smul]
    have q : v⁻¹ * j.val * v ∈ π.ker := Subgroup.Normal.conj_mem' inferInstance _ j.property _
    have e := congrArg (fun s : P.S => v.val • s) (hs ⟨_,q⟩)
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,← mul_smul,mul_inv_cancel_left,← mul_assoc,
      mul_inv_cancel,one_mul] using e
  rw [ev _ mv,ev _ mem]
  exact congrArg (algebraMap E (AlgebraicClosure E) : E → _) (fix
    ⟨M.j s,mem,int s⟩ ⟨_,mv,int _⟩ (M.acts Y z s).symm).symm

end Frame
end Detectors

end CatLib.Frobenius.External.Companion.Specialization
